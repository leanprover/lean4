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
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
v___x_120_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___lam__0(v___y_116_, v_pos_110_);
lean_dec_ref(v_pos_110_);
v___x_121_ = lean_string_append(v___x_119_, v___x_120_);
lean_dec_ref(v___x_120_);
v___x_122_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__2));
v___x_123_ = lean_string_append(v___x_121_, v___x_122_);
v___x_124_ = lean_string_append(v___x_123_, v___y_118_);
lean_dec_ref(v___y_118_);
v___x_125_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_126_ = lean_string_append(v___x_124_, v___x_125_);
v___x_127_ = lean_string_append(v___x_126_, v___y_117_);
lean_dec_ref(v___y_117_);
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
v___y_116_ = v_val_133_;
v___y_117_ = v_str_129_;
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
v___y_116_ = v_val_133_;
v___y_117_ = v_str_129_;
v___y_118_ = v___x_139_;
goto v___jp_115_;
}
}
else
{
lean_object* v_val_130_; lean_object* v___x_131_; 
v_val_130_ = lean_ctor_get(v_reportPos_x3f_86_, 0);
v___x_131_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__3));
v___y_116_ = v_val_130_;
v___y_117_ = v_str_129_;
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
default: 
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__6));
v___x_148_ = lean_string_append(v___x_147_, v_str_141_);
lean_dec_ref(v_str_141_);
v_str_129_ = v___x_148_;
goto v___jp_128_;
}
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
default: 
{
lean_dec_ref(v_s_1152_);
return v_b_1155_;
}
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
default: 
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg(lean_object* v_hi_1519_, lean_object* v_pivot_1520_, lean_object* v_as_1521_, lean_object* v_i_1522_, lean_object* v_k_1523_){
_start:
{
uint8_t v___x_1524_; 
v___x_1524_ = lean_nat_dec_lt(v_k_1523_, v_hi_1519_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; lean_object* v___x_1526_; 
lean_dec(v_k_1523_);
v___x_1525_ = lean_array_fswap(v_as_1521_, v_i_1522_, v_hi_1519_);
v___x_1526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1526_, 0, v_i_1522_);
lean_ctor_set(v___x_1526_, 1, v___x_1525_);
return v___x_1526_;
}
else
{
lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1527_ = lean_array_fget_borrowed(v_as_1521_, v_k_1523_);
v___x_1528_ = lean_string_dec_lt(v___x_1527_, v_pivot_1520_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; lean_object* v___x_1530_; 
v___x_1529_ = lean_unsigned_to_nat(1u);
v___x_1530_ = lean_nat_add(v_k_1523_, v___x_1529_);
lean_dec(v_k_1523_);
v_k_1523_ = v___x_1530_;
goto _start;
}
else
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; 
v___x_1532_ = lean_array_fswap(v_as_1521_, v_i_1522_, v_k_1523_);
v___x_1533_ = lean_unsigned_to_nat(1u);
v___x_1534_ = lean_nat_add(v_i_1522_, v___x_1533_);
lean_dec(v_i_1522_);
v___x_1535_ = lean_nat_add(v_k_1523_, v___x_1533_);
lean_dec(v_k_1523_);
v_as_1521_ = v___x_1532_;
v_i_1522_ = v___x_1534_;
v_k_1523_ = v___x_1535_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg___boxed(lean_object* v_hi_1537_, lean_object* v_pivot_1538_, lean_object* v_as_1539_, lean_object* v_i_1540_, lean_object* v_k_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg(v_hi_1537_, v_pivot_1538_, v_as_1539_, v_i_1540_, v_k_1541_);
lean_dec_ref(v_pivot_1538_);
lean_dec(v_hi_1537_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(lean_object* v_n_1543_, lean_object* v_as_1544_, lean_object* v_lo_1545_, lean_object* v_hi_1546_){
_start:
{
lean_object* v___y_1548_; uint8_t v___x_1558_; 
v___x_1558_ = lean_nat_dec_lt(v_lo_1545_, v_hi_1546_);
if (v___x_1558_ == 0)
{
lean_dec(v_lo_1545_);
return v_as_1544_;
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v_mid_1561_; lean_object* v___y_1563_; lean_object* v___y_1569_; lean_object* v___x_1574_; lean_object* v___x_1575_; uint8_t v___x_1576_; 
v___x_1559_ = lean_nat_add(v_lo_1545_, v_hi_1546_);
v___x_1560_ = lean_unsigned_to_nat(1u);
v_mid_1561_ = lean_nat_shiftr(v___x_1559_, v___x_1560_);
lean_dec(v___x_1559_);
v___x_1574_ = lean_array_fget_borrowed(v_as_1544_, v_mid_1561_);
v___x_1575_ = lean_array_fget_borrowed(v_as_1544_, v_lo_1545_);
v___x_1576_ = lean_string_dec_lt(v___x_1574_, v___x_1575_);
if (v___x_1576_ == 0)
{
v___y_1569_ = v_as_1544_;
goto v___jp_1568_;
}
else
{
lean_object* v___x_1577_; 
v___x_1577_ = lean_array_fswap(v_as_1544_, v_lo_1545_, v_mid_1561_);
v___y_1569_ = v___x_1577_;
goto v___jp_1568_;
}
v___jp_1562_:
{
lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v___x_1566_; 
v___x_1564_ = lean_array_fget_borrowed(v___y_1563_, v_mid_1561_);
v___x_1565_ = lean_array_fget_borrowed(v___y_1563_, v_hi_1546_);
v___x_1566_ = lean_string_dec_lt(v___x_1564_, v___x_1565_);
if (v___x_1566_ == 0)
{
lean_dec(v_mid_1561_);
v___y_1548_ = v___y_1563_;
goto v___jp_1547_;
}
else
{
lean_object* v___x_1567_; 
v___x_1567_ = lean_array_fswap(v___y_1563_, v_mid_1561_, v_hi_1546_);
lean_dec(v_mid_1561_);
v___y_1548_ = v___x_1567_;
goto v___jp_1547_;
}
}
v___jp_1568_:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; uint8_t v___x_1572_; 
v___x_1570_ = lean_array_fget_borrowed(v___y_1569_, v_hi_1546_);
v___x_1571_ = lean_array_fget_borrowed(v___y_1569_, v_lo_1545_);
v___x_1572_ = lean_string_dec_lt(v___x_1570_, v___x_1571_);
if (v___x_1572_ == 0)
{
v___y_1563_ = v___y_1569_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_array_fswap(v___y_1569_, v_lo_1545_, v_hi_1546_);
v___y_1563_ = v___x_1573_;
goto v___jp_1562_;
}
}
}
v___jp_1547_:
{
lean_object* v_pivot_1549_; lean_object* v___x_1550_; lean_object* v_fst_1551_; lean_object* v_snd_1552_; uint8_t v___x_1553_; 
v_pivot_1549_ = lean_array_fget(v___y_1548_, v_hi_1546_);
lean_inc_n(v_lo_1545_, 2);
v___x_1550_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg(v_hi_1546_, v_pivot_1549_, v___y_1548_, v_lo_1545_, v_lo_1545_);
lean_dec(v_pivot_1549_);
v_fst_1551_ = lean_ctor_get(v___x_1550_, 0);
lean_inc(v_fst_1551_);
v_snd_1552_ = lean_ctor_get(v___x_1550_, 1);
lean_inc(v_snd_1552_);
lean_dec_ref(v___x_1550_);
v___x_1553_ = lean_nat_dec_le(v_hi_1546_, v_fst_1551_);
if (v___x_1553_ == 0)
{
lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
v___x_1554_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_n_1543_, v_snd_1552_, v_lo_1545_, v_fst_1551_);
v___x_1555_ = lean_unsigned_to_nat(1u);
v___x_1556_ = lean_nat_add(v_fst_1551_, v___x_1555_);
lean_dec(v_fst_1551_);
v_as_1544_ = v___x_1554_;
v_lo_1545_ = v___x_1556_;
goto _start;
}
else
{
lean_dec(v_fst_1551_);
lean_dec(v_lo_1545_);
return v_snd_1552_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg___boxed(lean_object* v_n_1578_, lean_object* v_as_1579_, lean_object* v_lo_1580_, lean_object* v_hi_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_n_1578_, v_as_1579_, v_lo_1580_, v_hi_1581_);
lean_dec(v_hi_1581_);
lean_dec(v_n_1578_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(uint8_t v_mode_1583_, lean_object* v_msgs_1584_){
_start:
{
if (v_mode_1583_ == 0)
{
return v_msgs_1584_;
}
else
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___y_1588_; lean_object* v___y_1589_; lean_object* v___x_1592_; uint8_t v___x_1593_; 
v___x_1585_ = lean_array_mk(v_msgs_1584_);
v___x_1586_ = lean_array_get_size(v___x_1585_);
v___x_1592_ = lean_unsigned_to_nat(0u);
v___x_1593_ = lean_nat_dec_eq(v___x_1586_, v___x_1592_);
if (v___x_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___y_1597_; uint8_t v___x_1599_; 
v___x_1594_ = lean_unsigned_to_nat(1u);
v___x_1595_ = lean_nat_sub(v___x_1586_, v___x_1594_);
v___x_1599_ = lean_nat_dec_le(v___x_1592_, v___x_1595_);
if (v___x_1599_ == 0)
{
lean_inc(v___x_1595_);
v___y_1597_ = v___x_1595_;
goto v___jp_1596_;
}
else
{
v___y_1597_ = v___x_1592_;
goto v___jp_1596_;
}
v___jp_1596_:
{
uint8_t v___x_1598_; 
v___x_1598_ = lean_nat_dec_le(v___y_1597_, v___x_1595_);
if (v___x_1598_ == 0)
{
lean_dec(v___x_1595_);
lean_inc(v___y_1597_);
v___y_1588_ = v___y_1597_;
v___y_1589_ = v___y_1597_;
goto v___jp_1587_;
}
else
{
v___y_1588_ = v___y_1597_;
v___y_1589_ = v___x_1595_;
goto v___jp_1587_;
}
}
}
else
{
lean_object* v___x_1600_; 
v___x_1600_ = lean_array_to_list(v___x_1585_);
return v___x_1600_;
}
v___jp_1587_:
{
lean_object* v___x_1590_; lean_object* v___x_1591_; 
v___x_1590_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v___x_1586_, v___x_1585_, v___y_1588_, v___y_1589_);
lean_dec(v___y_1589_);
v___x_1591_ = lean_array_to_list(v___x_1590_);
return v___x_1591_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply___boxed(lean_object* v_mode_1601_, lean_object* v_msgs_1602_){
_start:
{
uint8_t v_mode_boxed_1603_; lean_object* v_res_1604_; 
v_mode_boxed_1603_ = lean_unbox(v_mode_1601_);
v_res_1604_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v_mode_boxed_1603_, v_msgs_1602_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(lean_object* v_n_1605_, lean_object* v_as_1606_, lean_object* v_lo_1607_, lean_object* v_hi_1608_, lean_object* v_w_1609_, lean_object* v_hlo_1610_, lean_object* v_hhi_1611_){
_start:
{
lean_object* v___x_1612_; 
v___x_1612_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___redArg(v_n_1605_, v_as_1606_, v_lo_1607_, v_hi_1608_);
return v___x_1612_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0___boxed(lean_object* v_n_1613_, lean_object* v_as_1614_, lean_object* v_lo_1615_, lean_object* v_hi_1616_, lean_object* v_w_1617_, lean_object* v_hlo_1618_, lean_object* v_hhi_1619_){
_start:
{
lean_object* v_res_1620_; 
v_res_1620_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0(v_n_1613_, v_as_1614_, v_lo_1615_, v_hi_1616_, v_w_1617_, v_hlo_1618_, v_hhi_1619_);
lean_dec(v_hi_1616_);
lean_dec(v_n_1613_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0(lean_object* v_n_1621_, lean_object* v_lo_1622_, lean_object* v_hi_1623_, lean_object* v_hhi_1624_, lean_object* v_pivot_1625_, lean_object* v_as_1626_, lean_object* v_i_1627_, lean_object* v_k_1628_, lean_object* v_ilo_1629_, lean_object* v_ik_1630_, lean_object* v_w_1631_){
_start:
{
lean_object* v___x_1632_; 
v___x_1632_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___redArg(v_hi_1623_, v_pivot_1625_, v_as_1626_, v_i_1627_, v_k_1628_);
return v___x_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0___boxed(lean_object* v_n_1633_, lean_object* v_lo_1634_, lean_object* v_hi_1635_, lean_object* v_hhi_1636_, lean_object* v_pivot_1637_, lean_object* v_as_1638_, lean_object* v_i_1639_, lean_object* v_k_1640_, lean_object* v_ilo_1641_, lean_object* v_ik_1642_, lean_object* v_w_1643_){
_start:
{
lean_object* v_res_1644_; 
v_res_1644_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply_spec__0_spec__0(v_n_1633_, v_lo_1634_, v_hi_1635_, v_hhi_1636_, v_pivot_1637_, v_as_1638_, v_i_1639_, v_k_1640_, v_ilo_1641_, v_ik_1642_, v_w_1643_);
lean_dec_ref(v_pivot_1637_);
lean_dec(v_hi_1635_);
lean_dec(v_lo_1634_);
lean_dec(v_n_1633_);
return v_res_1644_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(lean_object* v_as_1645_, size_t v_i_1646_, size_t v_stop_1647_, lean_object* v_b_1648_){
_start:
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_usize_dec_eq(v_i_1646_, v_stop_1647_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; lean_object* v_diagnostics_1651_; lean_object* v_msgLog_1652_; lean_object* v___x_1653_; size_t v___x_1654_; size_t v___x_1655_; 
v___x_1650_ = lean_array_uget_borrowed(v_as_1645_, v_i_1646_);
v_diagnostics_1651_ = lean_ctor_get(v___x_1650_, 1);
v_msgLog_1652_ = lean_ctor_get(v_diagnostics_1651_, 0);
lean_inc_ref(v_msgLog_1652_);
v___x_1653_ = l_Lean_MessageLog_append(v_b_1648_, v_msgLog_1652_);
v___x_1654_ = ((size_t)1ULL);
v___x_1655_ = lean_usize_add(v_i_1646_, v___x_1654_);
v_i_1646_ = v___x_1655_;
v_b_1648_ = v___x_1653_;
goto _start;
}
else
{
return v_b_1648_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0___boxed(lean_object* v_as_1657_, lean_object* v_i_1658_, lean_object* v_stop_1659_, lean_object* v_b_1660_){
_start:
{
size_t v_i_boxed_1661_; size_t v_stop_boxed_1662_; lean_object* v_res_1663_; 
v_i_boxed_1661_ = lean_unbox_usize(v_i_1658_);
lean_dec(v_i_1658_);
v_stop_boxed_1662_ = lean_unbox_usize(v_stop_1659_);
lean_dec(v_stop_1659_);
v_res_1663_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v_as_1657_, v_i_boxed_1661_, v_stop_boxed_1662_, v_b_1660_);
lean_dec_ref(v_as_1657_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(lean_object* v_as_1664_, size_t v_i_1665_, size_t v_stop_1666_, lean_object* v_b_1667_){
_start:
{
lean_object* v___y_1669_; uint8_t v___x_1673_; 
v___x_1673_ = lean_usize_dec_eq(v_i_1665_, v_stop_1666_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; uint8_t v___x_1680_; 
v___x_1674_ = lean_array_uget_borrowed(v_as_1664_, v_i_1665_);
v___x_1675_ = l_Lean_MessageLog_empty;
lean_inc(v___x_1674_);
v___x_1676_ = l_Lean_Language_SnapshotTask_get___redArg(v___x_1674_);
v___x_1677_ = l_Lean_Language_SnapshotTree_getAll(v___x_1676_);
v___x_1678_ = lean_unsigned_to_nat(0u);
v___x_1679_ = lean_array_get_size(v___x_1677_);
v___x_1680_ = lean_nat_dec_lt(v___x_1678_, v___x_1679_);
if (v___x_1680_ == 0)
{
lean_object* v___x_1681_; 
lean_dec_ref(v___x_1677_);
v___x_1681_ = l_Lean_MessageLog_append(v_b_1667_, v___x_1675_);
v___y_1669_ = v___x_1681_;
goto v___jp_1668_;
}
else
{
size_t v___x_1682_; size_t v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1682_ = ((size_t)0ULL);
v___x_1683_ = lean_usize_of_nat(v___x_1679_);
v___x_1684_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__0(v___x_1677_, v___x_1682_, v___x_1683_, v___x_1675_);
lean_dec_ref(v___x_1677_);
v___x_1685_ = l_Lean_MessageLog_append(v_b_1667_, v___x_1684_);
v___y_1669_ = v___x_1685_;
goto v___jp_1668_;
}
}
else
{
return v_b_1667_;
}
v___jp_1668_:
{
size_t v___x_1670_; size_t v___x_1671_; 
v___x_1670_ = ((size_t)1ULL);
v___x_1671_ = lean_usize_add(v_i_1665_, v___x_1670_);
v_i_1665_ = v___x_1671_;
v_b_1667_ = v___y_1669_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1___boxed(lean_object* v_as_1686_, lean_object* v_i_1687_, lean_object* v_stop_1688_, lean_object* v_b_1689_){
_start:
{
size_t v_i_boxed_1690_; size_t v_stop_boxed_1691_; lean_object* v_res_1692_; 
v_i_boxed_1690_ = lean_unbox_usize(v_i_1687_);
lean_dec(v_i_1687_);
v_stop_boxed_1691_ = lean_unbox_usize(v_stop_1688_);
lean_dec(v_stop_1688_);
v_res_1692_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_as_1686_, v_i_boxed_1690_, v_stop_boxed_1691_, v_b_1689_);
lean_dec_ref(v_as_1686_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(lean_object* v_cmd_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_){
_start:
{
lean_object* v_fileName_1699_; lean_object* v_fileMap_1700_; lean_object* v_currRecDepth_1701_; lean_object* v_cmdPos_1702_; lean_object* v_macroStack_1703_; lean_object* v_quotContext_x3f_1704_; lean_object* v_currMacroScope_1705_; lean_object* v_ref_1706_; lean_object* v_cancelTk_x3f_1707_; uint8_t v_suppressElabErrors_1708_; uint8_t v_checkDeprecated_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v_fileName_1699_ = lean_ctor_get(v_a_1696_, 0);
v_fileMap_1700_ = lean_ctor_get(v_a_1696_, 1);
v_currRecDepth_1701_ = lean_ctor_get(v_a_1696_, 2);
v_cmdPos_1702_ = lean_ctor_get(v_a_1696_, 3);
v_macroStack_1703_ = lean_ctor_get(v_a_1696_, 4);
v_quotContext_x3f_1704_ = lean_ctor_get(v_a_1696_, 5);
v_currMacroScope_1705_ = lean_ctor_get(v_a_1696_, 6);
v_ref_1706_ = lean_ctor_get(v_a_1696_, 7);
v_cancelTk_x3f_1707_ = lean_ctor_get(v_a_1696_, 9);
v_suppressElabErrors_1708_ = lean_ctor_get_uint8(v_a_1696_, sizeof(void*)*10);
v_checkDeprecated_1709_ = lean_ctor_get_uint8(v_a_1696_, sizeof(void*)*10 + 1);
v___x_1710_ = lean_box(0);
lean_inc(v_cancelTk_x3f_1707_);
lean_inc(v_ref_1706_);
lean_inc(v_currMacroScope_1705_);
lean_inc(v_quotContext_x3f_1704_);
lean_inc(v_macroStack_1703_);
lean_inc(v_cmdPos_1702_);
lean_inc(v_currRecDepth_1701_);
lean_inc_ref(v_fileMap_1700_);
lean_inc_ref(v_fileName_1699_);
v___x_1711_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1711_, 0, v_fileName_1699_);
lean_ctor_set(v___x_1711_, 1, v_fileMap_1700_);
lean_ctor_set(v___x_1711_, 2, v_currRecDepth_1701_);
lean_ctor_set(v___x_1711_, 3, v_cmdPos_1702_);
lean_ctor_set(v___x_1711_, 4, v_macroStack_1703_);
lean_ctor_set(v___x_1711_, 5, v_quotContext_x3f_1704_);
lean_ctor_set(v___x_1711_, 6, v_currMacroScope_1705_);
lean_ctor_set(v___x_1711_, 7, v_ref_1706_);
lean_ctor_set(v___x_1711_, 8, v___x_1710_);
lean_ctor_set(v___x_1711_, 9, v_cancelTk_x3f_1707_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*10, v_suppressElabErrors_1708_);
lean_ctor_set_uint8(v___x_1711_, sizeof(void*)*10 + 1, v_checkDeprecated_1709_);
v___x_1712_ = l_Lean_Elab_Command_elabCommandTopLevel(v_cmd_1695_, v___x_1711_, v_a_1697_);
lean_dec_ref_known(v___x_1711_, 10);
if (lean_ptr_tag(v___x_1712_) == 0)
{
lean_object* v___x_1714_; uint8_t v_isShared_1715_; uint8_t v_isSharedCheck_1756_; 
v_isSharedCheck_1756_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_1756_ == 0)
{
lean_object* v_unused_1757_; 
v_unused_1757_ = lean_ctor_get(v___x_1712_, 0);
lean_dec(v_unused_1757_);
v___x_1714_ = v___x_1712_;
v_isShared_1715_ = v_isSharedCheck_1756_;
goto v_resetjp_1713_;
}
else
{
lean_dec(v___x_1712_);
v___x_1714_ = lean_box(0);
v_isShared_1715_ = v_isSharedCheck_1756_;
goto v_resetjp_1713_;
}
v_resetjp_1713_:
{
lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v_messages_1718_; lean_object* v___y_1720_; lean_object* v_snapshotTasks_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; uint8_t v___x_1752_; 
v___x_1716_ = lean_st_ref_get(v_a_1697_);
v___x_1717_ = lean_st_ref_get(v_a_1697_);
v_messages_1718_ = lean_ctor_get(v___x_1716_, 1);
lean_inc_ref(v_messages_1718_);
lean_dec(v___x_1716_);
v_snapshotTasks_1748_ = lean_ctor_get(v___x_1717_, 10);
lean_inc_ref(v_snapshotTasks_1748_);
lean_dec(v___x_1717_);
v___x_1749_ = l_Lean_MessageLog_empty;
v___x_1750_ = lean_unsigned_to_nat(0u);
v___x_1751_ = lean_array_get_size(v_snapshotTasks_1748_);
v___x_1752_ = lean_nat_dec_lt(v___x_1750_, v___x_1751_);
if (v___x_1752_ == 0)
{
lean_dec_ref(v_snapshotTasks_1748_);
v___y_1720_ = v___x_1749_;
goto v___jp_1719_;
}
else
{
size_t v___x_1753_; size_t v___x_1754_; lean_object* v___x_1755_; 
v___x_1753_ = ((size_t)0ULL);
v___x_1754_ = lean_usize_of_nat(v___x_1751_);
v___x_1755_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages_spec__1(v_snapshotTasks_1748_, v___x_1753_, v___x_1754_, v___x_1749_);
lean_dec_ref(v_snapshotTasks_1748_);
v___y_1720_ = v___x_1755_;
goto v___jp_1719_;
}
v___jp_1719_:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v_env_1723_; lean_object* v_messages_1724_; lean_object* v_scopes_1725_; lean_object* v_usedQuotCtxts_1726_; lean_object* v_nextMacroScope_1727_; lean_object* v_maxRecDepth_1728_; lean_object* v_ngen_1729_; lean_object* v_auxDeclNGen_1730_; lean_object* v_infoState_1731_; lean_object* v_traceState_1732_; lean_object* v_prevLinterStates_1733_; lean_object* v_codeQualityEntryTasks_1734_; lean_object* v___x_1736_; uint8_t v_isShared_1737_; uint8_t v_isSharedCheck_1746_; 
v___x_1721_ = l_Lean_MessageLog_append(v_messages_1718_, v___y_1720_);
v___x_1722_ = lean_st_ref_take(v_a_1697_);
v_env_1723_ = lean_ctor_get(v___x_1722_, 0);
v_messages_1724_ = lean_ctor_get(v___x_1722_, 1);
v_scopes_1725_ = lean_ctor_get(v___x_1722_, 2);
v_usedQuotCtxts_1726_ = lean_ctor_get(v___x_1722_, 3);
v_nextMacroScope_1727_ = lean_ctor_get(v___x_1722_, 4);
v_maxRecDepth_1728_ = lean_ctor_get(v___x_1722_, 5);
v_ngen_1729_ = lean_ctor_get(v___x_1722_, 6);
v_auxDeclNGen_1730_ = lean_ctor_get(v___x_1722_, 7);
v_infoState_1731_ = lean_ctor_get(v___x_1722_, 8);
v_traceState_1732_ = lean_ctor_get(v___x_1722_, 9);
v_prevLinterStates_1733_ = lean_ctor_get(v___x_1722_, 11);
v_codeQualityEntryTasks_1734_ = lean_ctor_get(v___x_1722_, 12);
v_isSharedCheck_1746_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1746_ == 0)
{
lean_object* v_unused_1747_; 
v_unused_1747_ = lean_ctor_get(v___x_1722_, 10);
lean_dec(v_unused_1747_);
v___x_1736_ = v___x_1722_;
v_isShared_1737_ = v_isSharedCheck_1746_;
goto v_resetjp_1735_;
}
else
{
lean_inc(v_codeQualityEntryTasks_1734_);
lean_inc(v_prevLinterStates_1733_);
lean_inc(v_traceState_1732_);
lean_inc(v_infoState_1731_);
lean_inc(v_auxDeclNGen_1730_);
lean_inc(v_ngen_1729_);
lean_inc(v_maxRecDepth_1728_);
lean_inc(v_nextMacroScope_1727_);
lean_inc(v_usedQuotCtxts_1726_);
lean_inc(v_scopes_1725_);
lean_inc(v_messages_1724_);
lean_inc(v_env_1723_);
lean_dec(v___x_1722_);
v___x_1736_ = lean_box(0);
v_isShared_1737_ = v_isSharedCheck_1746_;
goto v_resetjp_1735_;
}
v_resetjp_1735_:
{
lean_object* v___x_1738_; lean_object* v___x_1740_; 
v___x_1738_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___closed__0));
if (v_isShared_1737_ == 0)
{
lean_ctor_set(v___x_1736_, 10, v___x_1738_);
v___x_1740_ = v___x_1736_;
goto v_reusejp_1739_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v_env_1723_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_messages_1724_);
lean_ctor_set(v_reuseFailAlloc_1745_, 2, v_scopes_1725_);
lean_ctor_set(v_reuseFailAlloc_1745_, 3, v_usedQuotCtxts_1726_);
lean_ctor_set(v_reuseFailAlloc_1745_, 4, v_nextMacroScope_1727_);
lean_ctor_set(v_reuseFailAlloc_1745_, 5, v_maxRecDepth_1728_);
lean_ctor_set(v_reuseFailAlloc_1745_, 6, v_ngen_1729_);
lean_ctor_set(v_reuseFailAlloc_1745_, 7, v_auxDeclNGen_1730_);
lean_ctor_set(v_reuseFailAlloc_1745_, 8, v_infoState_1731_);
lean_ctor_set(v_reuseFailAlloc_1745_, 9, v_traceState_1732_);
lean_ctor_set(v_reuseFailAlloc_1745_, 10, v___x_1738_);
lean_ctor_set(v_reuseFailAlloc_1745_, 11, v_prevLinterStates_1733_);
lean_ctor_set(v_reuseFailAlloc_1745_, 12, v_codeQualityEntryTasks_1734_);
v___x_1740_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1739_;
}
v_reusejp_1739_:
{
lean_object* v___x_1741_; lean_object* v___x_1743_; 
v___x_1741_ = lean_st_ref_put(v_a_1697_, v___x_1740_);
if (v_isShared_1715_ == 0)
{
lean_ctor_set(v___x_1714_, 0, v___x_1721_);
v___x_1743_ = v___x_1714_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1721_);
v___x_1743_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
return v___x_1743_;
}
}
}
}
}
}
else
{
lean_object* v_a_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1765_; 
v_a_1758_ = lean_ctor_get(v___x_1712_, 0);
v_isSharedCheck_1765_ = !lean_is_exclusive(v___x_1712_);
if (v_isSharedCheck_1765_ == 0)
{
v___x_1760_ = v___x_1712_;
v_isShared_1761_ = v_isSharedCheck_1765_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_a_1758_);
lean_dec(v___x_1712_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1765_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1763_; 
if (v_isShared_1761_ == 0)
{
v___x_1763_ = v___x_1760_;
goto v_reusejp_1762_;
}
else
{
lean_object* v_reuseFailAlloc_1764_; 
v_reuseFailAlloc_1764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1764_, 0, v_a_1758_);
v___x_1763_ = v_reuseFailAlloc_1764_;
goto v_reusejp_1762_;
}
v_reusejp_1762_:
{
return v___x_1763_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages___boxed(lean_object* v_cmd_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_){
_start:
{
lean_object* v_res_1770_; 
v_res_1770_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v_cmd_1766_, v_a_1767_, v_a_1768_);
lean_dec(v_a_1768_);
lean_dec_ref(v_a_1767_);
return v_res_1770_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(lean_object* v_opts_1771_, lean_object* v_opt_1772_){
_start:
{
lean_object* v_name_1773_; lean_object* v_defValue_1774_; lean_object* v_map_1775_; lean_object* v___x_1776_; 
v_name_1773_ = lean_ctor_get(v_opt_1772_, 0);
v_defValue_1774_ = lean_ctor_get(v_opt_1772_, 1);
v_map_1775_ = lean_ctor_get(v_opts_1771_, 0);
v___x_1776_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1775_, v_name_1773_);
if (!lean_is_scalar(v___x_1776_))
{
lean_object* v_val_1778_; 
v_val_1778_ = lean_ctor_get(v___x_1776_, 0);
lean_inc(v_val_1778_);
lean_dec_ref_known(v___x_1776_, 1);
if (lean_obj_tag(v_val_1778_) == 1)
{
uint8_t v_v_1779_; 
v_v_1779_ = lean_ctor_get_uint8(v_val_1778_, 0);
lean_dec_ref_known(v_val_1778_, 0);
return v_v_1779_;
}
else
{
uint8_t v___x_1780_; 
lean_dec(v_val_1778_);
v___x_1780_ = lean_unbox(v_defValue_1774_);
return v___x_1780_;
}
}
else
{
uint8_t v___x_1777_; 
v___x_1777_ = lean_unbox(v_defValue_1774_);
return v___x_1777_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4___boxed(lean_object* v_opts_1781_, lean_object* v_opt_1782_){
_start:
{
uint8_t v_res_1783_; lean_object* v_r_1784_; 
v_res_1783_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1781_, v_opt_1782_);
lean_dec_ref(v_opt_1782_);
lean_dec_ref(v_opts_1781_);
v_r_1784_ = lean_box(v_res_1783_);
return v_r_1784_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg(){
_start:
{
lean_object* v___x_1788_; 
v___x_1788_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___closed__0));
return v___x_1788_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg___boxed(lean_object* v___dummy_1789_){
_start:
{
lean_object* v_res_1790_; 
v_res_1790_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v_res_1790_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1791_; 
v___x_1791_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___redArg();
return v___x_1791_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(lean_object* v_s_1792_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___boxed(lean_object* v_s_1794_){
_start:
{
lean_object* v_res_1795_; 
v_res_1795_ = l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5(v_s_1794_);
lean_dec_ref(v_s_1794_);
return v_res_1795_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0(void){
_start:
{
lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1796_ = lean_box(1);
v___x_1797_ = l_Lean_MessageData_ofFormat(v___x_1796_);
return v___x_1797_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3(void){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1801_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__2));
v___x_1802_ = l_Lean_MessageData_ofFormat(v___x_1801_);
return v___x_1802_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(lean_object* v_x_1803_, lean_object* v_x_1804_){
_start:
{
if (!lean_is_scalar(v_x_1804_))
{
lean_object* v_head_1805_; lean_object* v_tail_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1828_; 
v_head_1805_ = lean_ctor_get(v_x_1804_, 0);
v_tail_1806_ = lean_ctor_get(v_x_1804_, 1);
v_isSharedCheck_1828_ = !lean_is_exclusive(v_x_1804_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1808_ = v_x_1804_;
v_isShared_1809_ = v_isSharedCheck_1828_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_tail_1806_);
lean_inc(v_head_1805_);
lean_dec(v_x_1804_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1828_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v_before_1810_; lean_object* v___x_1812_; uint8_t v_isShared_1813_; uint8_t v_isSharedCheck_1826_; 
v_before_1810_ = lean_ctor_get(v_head_1805_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v_head_1805_);
if (v_isSharedCheck_1826_ == 0)
{
lean_object* v_unused_1827_; 
v_unused_1827_ = lean_ctor_get(v_head_1805_, 1);
lean_dec(v_unused_1827_);
v___x_1812_ = v_head_1805_;
v_isShared_1813_ = v_isSharedCheck_1826_;
goto v_resetjp_1811_;
}
else
{
lean_inc(v_before_1810_);
lean_dec(v_head_1805_);
v___x_1812_ = lean_box(0);
v_isShared_1813_ = v_isSharedCheck_1826_;
goto v_resetjp_1811_;
}
v_resetjp_1811_:
{
lean_object* v___x_1814_; lean_object* v___x_1816_; 
v___x_1814_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0);
if (v_isShared_1813_ == 0)
{
lean_ctor_set_tag(v___x_1812_, 7);
lean_ctor_set(v___x_1812_, 1, v___x_1814_);
lean_ctor_set(v___x_1812_, 0, v_x_1803_);
v___x_1816_ = v___x_1812_;
goto v_reusejp_1815_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v_x_1803_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v___x_1814_);
v___x_1816_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1815_;
}
v_reusejp_1815_:
{
lean_object* v___x_1817_; lean_object* v___x_1819_; 
v___x_1817_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__3);
if (v_isShared_1809_ == 0)
{
lean_ctor_set_tag(v___x_1808_, 7);
lean_ctor_set(v___x_1808_, 1, v___x_1817_);
lean_ctor_set(v___x_1808_, 0, v___x_1816_);
v___x_1819_ = v___x_1808_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1816_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v___x_1817_);
v___x_1819_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; 
v___x_1820_ = l_Lean_MessageData_ofSyntax(v_before_1810_);
v___x_1821_ = l_Lean_indentD(v___x_1820_);
v___x_1822_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1819_);
lean_ctor_set(v___x_1822_, 1, v___x_1821_);
v_x_1803_ = v___x_1822_;
v_x_1804_ = v_tail_1806_;
goto _start;
}
}
}
}
}
else
{
return v_x_1803_;
}
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2(void){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__1));
v___x_1833_ = l_Lean_MessageData_ofFormat(v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(lean_object* v_msgData_1834_, lean_object* v_macroStack_1835_, lean_object* v___y_1836_){
_start:
{
lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v_scopes_1840_; lean_object* v___x_1841_; lean_object* v_opts_1842_; lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1838_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1839_ = lean_st_ref_get(v___y_1836_);
v_scopes_1840_ = lean_ctor_get(v___x_1839_, 2);
lean_inc(v_scopes_1840_);
lean_dec(v___x_1839_);
v___x_1841_ = l_List_head_x21___redArg(v___x_1838_, v_scopes_1840_);
lean_dec(v_scopes_1840_);
v_opts_1842_ = lean_ctor_get(v___x_1841_, 1);
lean_inc_ref(v_opts_1842_);
lean_dec(v___x_1841_);
v___x_1843_ = l_Lean_Elab_pp_macroStack;
v___x_1844_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_1842_, v___x_1843_);
lean_dec_ref(v_opts_1842_);
if (v___x_1844_ == 0)
{
lean_object* v___x_1845_; 
lean_dec(v_macroStack_1835_);
v___x_1845_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1845_, 0, v_msgData_1834_);
return v___x_1845_;
}
else
{
if (!lean_is_scalar(v_macroStack_1835_))
{
lean_object* v_head_1847_; lean_object* v_after_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1863_; 
v_head_1847_ = lean_ctor_get(v_macroStack_1835_, 0);
lean_inc(v_head_1847_);
v_after_1848_ = lean_ctor_get(v_head_1847_, 1);
v_isSharedCheck_1863_ = !lean_is_exclusive(v_head_1847_);
if (v_isSharedCheck_1863_ == 0)
{
lean_object* v_unused_1864_; 
v_unused_1864_ = lean_ctor_get(v_head_1847_, 0);
lean_dec(v_unused_1864_);
v___x_1850_ = v_head_1847_;
v_isShared_1851_ = v_isSharedCheck_1863_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_after_1848_);
lean_dec(v_head_1847_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1863_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1852_; lean_object* v___x_1854_; 
v___x_1852_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46___closed__0);
if (v_isShared_1851_ == 0)
{
lean_ctor_set_tag(v___x_1850_, 7);
lean_ctor_set(v___x_1850_, 1, v___x_1852_);
lean_ctor_set(v___x_1850_, 0, v_msgData_1834_);
v___x_1854_ = v___x_1850_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1862_; 
v_reuseFailAlloc_1862_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1862_, 0, v_msgData_1834_);
lean_ctor_set(v_reuseFailAlloc_1862_, 1, v___x_1852_);
v___x_1854_ = v_reuseFailAlloc_1862_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v_msgData_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; 
v___x_1855_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___closed__2);
v___x_1856_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1854_);
lean_ctor_set(v___x_1856_, 1, v___x_1855_);
v___x_1857_ = l_Lean_MessageData_ofSyntax(v_after_1848_);
v___x_1858_ = l_Lean_indentD(v___x_1857_);
v_msgData_1859_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_1859_, 0, v___x_1856_);
lean_ctor_set(v_msgData_1859_, 1, v___x_1858_);
v___x_1860_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40_spec__46(v_msgData_1859_, v_macroStack_1835_);
v___x_1861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1860_);
return v___x_1861_;
}
}
}
else
{
lean_object* v___x_1846_; 
v___x_1846_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1846_, 0, v_msgData_1834_);
return v___x_1846_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg___boxed(lean_object* v_msgData_1865_, lean_object* v_macroStack_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v_res_1869_; 
v_res_1869_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_1865_, v_macroStack_1866_, v___y_1867_);
lean_dec(v___y_1867_);
return v_res_1869_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1870_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; 
v___x_1871_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__0);
v___x_1872_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1872_, 0, v___x_1871_);
return v___x_1872_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
v___x_1873_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1874_ = lean_unsigned_to_nat(0u);
v___x_1875_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
lean_ctor_set(v___x_1875_, 2, v___x_1874_);
lean_ctor_set(v___x_1875_, 3, v___x_1874_);
lean_ctor_set(v___x_1875_, 4, v___x_1873_);
lean_ctor_set(v___x_1875_, 5, v___x_1873_);
lean_ctor_set(v___x_1875_, 6, v___x_1873_);
lean_ctor_set(v___x_1875_, 7, v___x_1873_);
lean_ctor_set(v___x_1875_, 8, v___x_1873_);
lean_ctor_set(v___x_1875_, 9, v___x_1873_);
lean_ctor_set(v___x_1875_, 10, v___x_1873_);
return v___x_1875_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; 
v___x_1876_ = lean_unsigned_to_nat(32u);
v___x_1877_ = lean_mk_empty_array_with_capacity(v___x_1876_);
v___x_1878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1878_, 0, v___x_1877_);
return v___x_1878_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; 
v___x_1879_ = ((size_t)5ULL);
v___x_1880_ = lean_unsigned_to_nat(0u);
v___x_1881_ = lean_unsigned_to_nat(32u);
v___x_1882_ = lean_mk_empty_array_with_capacity(v___x_1881_);
v___x_1883_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__3);
v___x_1884_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1884_, 0, v___x_1883_);
lean_ctor_set(v___x_1884_, 1, v___x_1882_);
lean_ctor_set(v___x_1884_, 2, v___x_1880_);
lean_ctor_set(v___x_1884_, 3, v___x_1880_);
lean_ctor_set_usize(v___x_1884_, 4, v___x_1879_);
return v___x_1884_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; 
v___x_1885_ = lean_box(1);
v___x_1886_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__4);
v___x_1887_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__1);
v___x_1888_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1888_, 0, v___x_1887_);
lean_ctor_set(v___x_1888_, 1, v___x_1886_);
lean_ctor_set(v___x_1888_, 2, v___x_1885_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(lean_object* v_msgData_1889_, lean_object* v___y_1890_){
_start:
{
lean_object* v___x_1892_; lean_object* v_env_1893_; uint8_t v___x_1894_; lean_object* v_env_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v_scopes_1898_; lean_object* v___x_1899_; lean_object* v_opts_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; 
v___x_1892_ = lean_st_ref_get(v___y_1890_);
v_env_1893_ = lean_ctor_get(v___x_1892_, 0);
lean_inc_ref(v_env_1893_);
lean_dec(v___x_1892_);
v___x_1894_ = 0;
v_env_1895_ = l_Lean_Environment_setRecordingDeps(v_env_1893_, v___x_1894_);
v___x_1896_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1897_ = lean_st_ref_get(v___y_1890_);
v_scopes_1898_ = lean_ctor_get(v___x_1897_, 2);
lean_inc(v_scopes_1898_);
lean_dec(v___x_1897_);
v___x_1899_ = l_List_head_x21___redArg(v___x_1896_, v_scopes_1898_);
lean_dec(v_scopes_1898_);
v_opts_1900_ = lean_ctor_get(v___x_1899_, 1);
lean_inc_ref(v_opts_1900_);
lean_dec(v___x_1899_);
v___x_1901_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__2);
v___x_1902_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___closed__5);
v___x_1903_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1903_, 0, v_env_1895_);
lean_ctor_set(v___x_1903_, 1, v___x_1901_);
lean_ctor_set(v___x_1903_, 2, v___x_1902_);
lean_ctor_set(v___x_1903_, 3, v_opts_1900_);
v___x_1904_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1903_);
lean_ctor_set(v___x_1904_, 1, v_msgData_1889_);
v___x_1905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1904_);
return v___x_1905_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg___boxed(lean_object* v_msgData_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_1906_, v___y_1907_);
lean_dec(v___y_1907_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(lean_object* v_msg_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
lean_object* v___x_1914_; 
v___x_1914_ = l_Lean_Elab_Command_getRef___redArg(v___y_1911_);
if (lean_ptr_tag(v___x_1914_) == 0)
{
lean_object* v_a_1915_; lean_object* v_macroStack_1916_; lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v_a_1919_; lean_object* v___x_1920_; lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1929_; 
v_a_1915_ = lean_ctor_get(v___x_1914_, 0);
lean_inc(v_a_1915_);
lean_dec_ref_known(v___x_1914_, 1);
v_macroStack_1916_ = lean_ctor_get(v___y_1911_, 4);
v___x_1917_ = l_Lean_Elab_getBetterRef(v_a_1915_, v_macroStack_1916_);
lean_dec(v_a_1915_);
v___x_1918_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msg_1910_, v___y_1912_);
v_a_1919_ = lean_ctor_get(v___x_1918_, 0);
lean_inc(v_a_1919_);
lean_dec_ref(v___x_1918_);
lean_inc(v_macroStack_1916_);
v___x_1920_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_a_1919_, v_macroStack_1916_, v___y_1912_);
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1929_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1929_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1929_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___x_1925_; lean_object* v___x_1927_; 
v___x_1925_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1925_, 0, v___x_1917_);
lean_ctor_set(v___x_1925_, 1, v_a_1921_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set_tag(v___x_1923_, 1);
lean_ctor_set(v___x_1923_, 0, v___x_1925_);
v___x_1927_ = v___x_1923_;
goto v_reusejp_1926_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1925_);
v___x_1927_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1926_;
}
v_reusejp_1926_:
{
return v___x_1927_;
}
}
}
else
{
lean_object* v_a_1930_; lean_object* v___x_1932_; uint8_t v_isShared_1933_; uint8_t v_isSharedCheck_1937_; 
lean_dec_ref(v_msg_1910_);
v_a_1930_ = lean_ctor_get(v___x_1914_, 0);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1914_);
if (v_isSharedCheck_1937_ == 0)
{
v___x_1932_ = v___x_1914_;
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
else
{
lean_inc(v_a_1930_);
lean_dec(v___x_1914_);
v___x_1932_ = lean_box(0);
v_isShared_1933_ = v_isSharedCheck_1937_;
goto v_resetjp_1931_;
}
v_resetjp_1931_:
{
lean_object* v___x_1935_; 
if (v_isShared_1933_ == 0)
{
v___x_1935_ = v___x_1932_;
goto v_reusejp_1934_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v_a_1930_);
v___x_1935_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1934_;
}
v_reusejp_1934_:
{
return v___x_1935_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg___boxed(lean_object* v_msg_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_){
_start:
{
lean_object* v_res_1942_; 
v_res_1942_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1938_, v___y_1939_, v___y_1940_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(lean_object* v_ref_1943_, lean_object* v_msg_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_){
_start:
{
lean_object* v___x_1948_; 
v___x_1948_ = l_Lean_Elab_Command_getRef___redArg(v___y_1945_);
if (lean_ptr_tag(v___x_1948_) == 0)
{
lean_object* v_a_1949_; lean_object* v_fileName_1950_; lean_object* v_fileMap_1951_; lean_object* v_currRecDepth_1952_; lean_object* v_cmdPos_1953_; lean_object* v_macroStack_1954_; lean_object* v_quotContext_x3f_1955_; lean_object* v_currMacroScope_1956_; lean_object* v_snap_x3f_1957_; lean_object* v_cancelTk_x3f_1958_; uint8_t v_suppressElabErrors_1959_; uint8_t v_checkDeprecated_1960_; lean_object* v_ref_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v_a_1949_ = lean_ctor_get(v___x_1948_, 0);
lean_inc(v_a_1949_);
lean_dec_ref_known(v___x_1948_, 1);
v_fileName_1950_ = lean_ctor_get(v___y_1945_, 0);
v_fileMap_1951_ = lean_ctor_get(v___y_1945_, 1);
v_currRecDepth_1952_ = lean_ctor_get(v___y_1945_, 2);
v_cmdPos_1953_ = lean_ctor_get(v___y_1945_, 3);
v_macroStack_1954_ = lean_ctor_get(v___y_1945_, 4);
v_quotContext_x3f_1955_ = lean_ctor_get(v___y_1945_, 5);
v_currMacroScope_1956_ = lean_ctor_get(v___y_1945_, 6);
v_snap_x3f_1957_ = lean_ctor_get(v___y_1945_, 8);
v_cancelTk_x3f_1958_ = lean_ctor_get(v___y_1945_, 9);
v_suppressElabErrors_1959_ = lean_ctor_get_uint8(v___y_1945_, sizeof(void*)*10);
v_checkDeprecated_1960_ = lean_ctor_get_uint8(v___y_1945_, sizeof(void*)*10 + 1);
v_ref_1961_ = l_Lean_replaceRef(v_ref_1943_, v_a_1949_);
lean_dec(v_a_1949_);
lean_inc(v_cancelTk_x3f_1958_);
lean_inc(v_snap_x3f_1957_);
lean_inc(v_currMacroScope_1956_);
lean_inc(v_quotContext_x3f_1955_);
lean_inc(v_macroStack_1954_);
lean_inc(v_cmdPos_1953_);
lean_inc(v_currRecDepth_1952_);
lean_inc_ref(v_fileMap_1951_);
lean_inc_ref(v_fileName_1950_);
v___x_1962_ = lean_alloc_ctor(0, 10, 2);
lean_ctor_set(v___x_1962_, 0, v_fileName_1950_);
lean_ctor_set(v___x_1962_, 1, v_fileMap_1951_);
lean_ctor_set(v___x_1962_, 2, v_currRecDepth_1952_);
lean_ctor_set(v___x_1962_, 3, v_cmdPos_1953_);
lean_ctor_set(v___x_1962_, 4, v_macroStack_1954_);
lean_ctor_set(v___x_1962_, 5, v_quotContext_x3f_1955_);
lean_ctor_set(v___x_1962_, 6, v_currMacroScope_1956_);
lean_ctor_set(v___x_1962_, 7, v_ref_1961_);
lean_ctor_set(v___x_1962_, 8, v_snap_x3f_1957_);
lean_ctor_set(v___x_1962_, 9, v_cancelTk_x3f_1958_);
lean_ctor_set_uint8(v___x_1962_, sizeof(void*)*10, v_suppressElabErrors_1959_);
lean_ctor_set_uint8(v___x_1962_, sizeof(void*)*10 + 1, v_checkDeprecated_1960_);
v___x_1963_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_1944_, v___x_1962_, v___y_1946_);
lean_dec_ref_known(v___x_1962_, 10);
return v___x_1963_;
}
else
{
lean_object* v_a_1964_; lean_object* v___x_1966_; uint8_t v_isShared_1967_; uint8_t v_isSharedCheck_1971_; 
lean_dec_ref(v_msg_1944_);
v_a_1964_ = lean_ctor_get(v___x_1948_, 0);
v_isSharedCheck_1971_ = !lean_is_exclusive(v___x_1948_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1966_ = v___x_1948_;
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
else
{
lean_inc(v_a_1964_);
lean_dec(v___x_1948_);
v___x_1966_ = lean_box(0);
v_isShared_1967_ = v_isSharedCheck_1971_;
goto v_resetjp_1965_;
}
v_resetjp_1965_:
{
lean_object* v___x_1969_; 
if (v_isShared_1967_ == 0)
{
v___x_1969_ = v___x_1966_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_a_1964_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg___boxed(lean_object* v_ref_1972_, lean_object* v_msg_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_){
_start:
{
lean_object* v_res_1977_; 
v_res_1977_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_1972_, v_msg_1973_, v___y_1974_, v___y_1975_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v_ref_1972_);
return v_res_1977_;
}
}
static lean_object* _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1(void){
_start:
{
lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__0));
v___x_1980_ = l_Lean_stringToMessageData(v___x_1979_);
return v___x_1980_;
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(lean_object* v_stx_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_){
_start:
{
lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1994_ = lean_unsigned_to_nat(1u);
v___x_1995_ = l_Lean_Syntax_getArg(v_stx_1984_, v___x_1994_);
if (lean_obj_tag(v___x_1995_) == 1)
{
lean_object* v_kind_1996_; 
v_kind_1996_ = lean_ctor_get(v___x_1995_, 1);
lean_inc(v_kind_1996_);
if (lean_obj_tag(v_kind_1996_) == 1)
{
lean_object* v_pre_1997_; 
v_pre_1997_ = lean_ctor_get(v_kind_1996_, 0);
lean_inc(v_pre_1997_);
if (lean_obj_tag(v_pre_1997_) == 1)
{
lean_object* v_pre_1998_; 
v_pre_1998_ = lean_ctor_get(v_pre_1997_, 0);
lean_inc(v_pre_1998_);
if (lean_obj_tag(v_pre_1998_) == 1)
{
lean_object* v_pre_1999_; 
v_pre_1999_ = lean_ctor_get(v_pre_1998_, 0);
lean_inc(v_pre_1999_);
if (lean_obj_tag(v_pre_1999_) == 1)
{
lean_object* v_pre_2000_; 
v_pre_2000_ = lean_ctor_get(v_pre_1999_, 0);
if (lean_obj_tag(v_pre_2000_) == 0)
{
lean_object* v_args_2001_; lean_object* v_str_2002_; lean_object* v_str_2003_; lean_object* v_str_2004_; lean_object* v_str_2005_; lean_object* v___x_2006_; uint8_t v___x_2007_; 
v_args_2001_ = lean_ctor_get(v___x_1995_, 2);
lean_inc_ref(v_args_2001_);
lean_dec_ref_known(v___x_1995_, 3);
v_str_2002_ = lean_ctor_get(v_kind_1996_, 1);
lean_inc_ref(v_str_2002_);
lean_dec_ref_known(v_kind_1996_, 2);
v_str_2003_ = lean_ctor_get(v_pre_1997_, 1);
lean_inc_ref(v_str_2003_);
lean_dec_ref_known(v_pre_1997_, 2);
v_str_2004_ = lean_ctor_get(v_pre_1998_, 1);
lean_inc_ref(v_str_2004_);
lean_dec_ref_known(v_pre_1998_, 2);
v_str_2005_ = lean_ctor_get(v_pre_1999_, 1);
lean_inc_ref(v_str_2005_);
lean_dec_ref_known(v_pre_1999_, 2);
v___x_2006_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_initFn___closed__5_00___x40_Lean_Elab_GuardMsgs_2868335979____hygCtx___hyg_4_));
v___x_2007_ = lean_string_dec_eq(v_str_2005_, v___x_2006_);
lean_dec_ref(v_str_2005_);
if (v___x_2007_ == 0)
{
lean_dec_ref(v_str_2004_);
lean_dec_ref(v_str_2003_);
lean_dec_ref(v_str_2002_);
lean_dec_ref(v_args_2001_);
goto v___jp_1988_;
}
else
{
lean_object* v___x_2008_; uint8_t v___x_2009_; 
v___x_2008_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__2));
v___x_2009_ = lean_string_dec_eq(v_str_2004_, v___x_2008_);
lean_dec_ref(v_str_2004_);
if (v___x_2009_ == 0)
{
lean_dec_ref(v_str_2003_);
lean_dec_ref(v_str_2002_);
lean_dec_ref(v_args_2001_);
goto v___jp_1988_;
}
else
{
lean_object* v___x_2010_; uint8_t v___x_2011_; 
v___x_2010_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__3));
v___x_2011_ = lean_string_dec_eq(v_str_2003_, v___x_2010_);
lean_dec_ref(v_str_2003_);
if (v___x_2011_ == 0)
{
lean_dec_ref(v_str_2002_);
lean_dec_ref(v_args_2001_);
goto v___jp_1988_;
}
else
{
lean_object* v___x_2012_; uint8_t v___x_2013_; 
v___x_2012_ = ((lean_object*)(l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__4));
v___x_2013_ = lean_string_dec_eq(v_str_2002_, v___x_2012_);
lean_dec_ref(v_str_2002_);
if (v___x_2013_ == 0)
{
lean_dec_ref(v_args_2001_);
goto v___jp_1988_;
}
else
{
lean_object* v___x_2014_; lean_object* v___x_2015_; uint8_t v___x_2016_; 
v___x_2014_ = lean_array_get_size(v_args_2001_);
v___x_2015_ = lean_unsigned_to_nat(2u);
v___x_2016_ = lean_nat_dec_eq(v___x_2014_, v___x_2015_);
if (v___x_2016_ == 0)
{
lean_dec_ref(v_args_2001_);
goto v___jp_1988_;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
v___x_2017_ = lean_unsigned_to_nat(0u);
v___x_2018_ = lean_array_fget(v_args_2001_, v___x_2017_);
lean_dec_ref(v_args_2001_);
if (lean_obj_tag(v___x_2018_) == 2)
{
lean_object* v_val_2019_; lean_object* v___x_2020_; 
lean_dec(v_stx_1984_);
v_val_2019_ = lean_ctor_get(v___x_2018_, 1);
lean_inc_ref(v_val_2019_);
lean_dec_ref_known(v___x_2018_, 2);
v___x_2020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2020_, 0, v_val_2019_);
return v___x_2020_;
}
else
{
lean_dec(v___x_2018_);
goto v___jp_1988_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_1999_, 2);
lean_dec_ref_known(v_pre_1998_, 2);
lean_dec_ref_known(v_pre_1997_, 2);
lean_dec_ref_known(v_kind_1996_, 2);
lean_dec_ref_known(v___x_1995_, 3);
goto v___jp_1988_;
}
}
else
{
lean_dec(v_pre_1999_);
lean_dec_ref_known(v_pre_1998_, 2);
lean_dec_ref_known(v_pre_1997_, 2);
lean_dec_ref_known(v_kind_1996_, 2);
lean_dec_ref_known(v___x_1995_, 3);
goto v___jp_1988_;
}
}
else
{
lean_dec_ref_known(v_pre_1997_, 2);
lean_dec(v_pre_1998_);
lean_dec_ref_known(v_kind_1996_, 2);
lean_dec_ref_known(v___x_1995_, 3);
goto v___jp_1988_;
}
}
else
{
lean_dec_ref_known(v_kind_1996_, 2);
lean_dec(v_pre_1997_);
lean_dec_ref_known(v___x_1995_, 3);
goto v___jp_1988_;
}
}
else
{
lean_dec(v_kind_1996_);
lean_dec_ref_known(v___x_1995_, 3);
goto v___jp_1988_;
}
}
else
{
lean_dec(v___x_1995_);
goto v___jp_1988_;
}
v___jp_1988_:
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v___x_1989_ = lean_obj_once(&l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1, &l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1_once, _init_l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___closed__1);
lean_inc(v_stx_1984_);
v___x_1990_ = l_Lean_MessageData_ofSyntax(v_stx_1984_);
v___x_1991_ = l_Lean_indentD(v___x_1990_);
v___x_1992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1992_, 0, v___x_1989_);
lean_ctor_set(v___x_1992_, 1, v___x_1991_);
v___x_1993_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_stx_1984_, v___x_1992_, v___y_1985_, v___y_1986_);
lean_dec(v_stx_1984_);
return v___x_1993_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10___boxed(lean_object* v_stx_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_, lean_object* v___y_2024_){
_start:
{
lean_object* v_res_2025_; 
v_res_2025_ = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_stx_2021_, v___y_2022_, v___y_2023_);
lean_dec(v___y_2023_);
lean_dec_ref(v___y_2022_);
return v_res_2025_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(lean_object* v_as_2026_, size_t v_sz_2027_, size_t v_i_2028_, lean_object* v_b_2029_){
_start:
{
lean_object* v_a_2031_; uint8_t v___x_2035_; 
v___x_2035_ = lean_usize_dec_lt(v_i_2028_, v_sz_2027_);
if (v___x_2035_ == 0)
{
return v_b_2029_;
}
else
{
lean_object* v_a_2036_; lean_object* v_fst_2037_; lean_object* v_snd_2038_; lean_object* v_out_2039_; uint8_t v___x_2040_; 
v_a_2036_ = lean_array_uget_borrowed(v_as_2026_, v_i_2028_);
v_fst_2037_ = lean_ctor_get(v_a_2036_, 0);
v_snd_2038_ = lean_ctor_get(v_a_2036_, 1);
v_out_2039_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2040_ = lean_string_dec_eq(v_snd_2038_, v_out_2039_);
if (v___x_2040_ == 0)
{
uint8_t v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
v___x_2041_ = lean_unbox(v_fst_2037_);
v___x_2042_ = l_Lean_Diff_Action_linePrefix(v___x_2041_);
v___x_2043_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__8));
v___x_2044_ = lean_string_append(v___x_2042_, v___x_2043_);
v___x_2045_ = lean_string_append(v___x_2044_, v_snd_2038_);
v___x_2046_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_2047_ = lean_string_append(v___x_2045_, v___x_2046_);
v___x_2048_ = lean_string_append(v_b_2029_, v___x_2047_);
lean_dec_ref(v___x_2047_);
v_a_2031_ = v___x_2048_;
goto v___jp_2030_;
}
else
{
uint8_t v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
v___x_2049_ = lean_unbox(v_fst_2037_);
v___x_2050_ = l_Lean_Diff_Action_linePrefix(v___x_2049_);
v___x_2051_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__0));
v___x_2052_ = lean_string_append(v___x_2050_, v___x_2051_);
v___x_2053_ = lean_string_append(v_b_2029_, v___x_2052_);
lean_dec_ref(v___x_2052_);
v_a_2031_ = v___x_2053_;
goto v___jp_2030_;
}
}
v___jp_2030_:
{
size_t v___x_2032_; size_t v___x_2033_; 
v___x_2032_ = ((size_t)1ULL);
v___x_2033_ = lean_usize_add(v_i_2028_, v___x_2032_);
v_i_2028_ = v___x_2033_;
v_b_2029_ = v_a_2031_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19___boxed(lean_object* v_as_2054_, lean_object* v_sz_2055_, lean_object* v_i_2056_, lean_object* v_b_2057_){
_start:
{
size_t v_sz_boxed_2058_; size_t v_i_boxed_2059_; lean_object* v_res_2060_; 
v_sz_boxed_2058_ = lean_unbox_usize(v_sz_2055_);
lean_dec(v_sz_2055_);
v_i_boxed_2059_ = lean_unbox_usize(v_i_2056_);
lean_dec(v_i_2056_);
v_res_2060_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_as_2054_, v_sz_boxed_2058_, v_i_boxed_2059_, v_b_2057_);
lean_dec_ref(v_as_2054_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(lean_object* v_lines_2061_){
_start:
{
lean_object* v_out_2062_; size_t v_sz_2063_; size_t v___x_2064_; lean_object* v___x_2065_; 
v_out_2062_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v_sz_2063_ = lean_array_size(v_lines_2061_);
v___x_2064_ = ((size_t)0ULL);
v___x_2065_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8_spec__19(v_lines_2061_, v_sz_2063_, v___x_2064_, v_out_2062_);
return v___x_2065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8___boxed(lean_object* v_lines_2066_){
_start:
{
lean_object* v_res_2067_; 
v_res_2067_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v_lines_2066_);
lean_dec_ref(v_lines_2066_);
return v_res_2067_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(lean_object* v_filterFn_2068_, lean_object* v_as_x27_2069_, lean_object* v_b_2070_){
_start:
{
if (!lean_is_scalar(v_as_x27_2069_))
{
lean_object* v_head_2073_; uint8_t v_isSilent_2074_; 
v_head_2073_ = lean_ctor_get(v_as_x27_2069_, 0);
v_isSilent_2074_ = lean_ctor_get_uint8(v_head_2073_, sizeof(void*)*5 + 2);
if (v_isSilent_2074_ == 0)
{
lean_object* v_tail_2075_; lean_object* v_fst_2076_; lean_object* v_snd_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2097_; 
v_tail_2075_ = lean_ctor_get(v_as_x27_2069_, 1);
v_fst_2076_ = lean_ctor_get(v_b_2070_, 0);
v_snd_2077_ = lean_ctor_get(v_b_2070_, 1);
v_isSharedCheck_2097_ = !lean_is_exclusive(v_b_2070_);
if (v_isSharedCheck_2097_ == 0)
{
v___x_2079_ = v_b_2070_;
v_isShared_2080_ = v_isSharedCheck_2097_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_snd_2077_);
lean_inc(v_fst_2076_);
lean_dec(v_b_2070_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2097_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2081_; uint8_t v___x_2082_; 
lean_inc_ref(v_filterFn_2068_);
lean_inc(v_head_2073_);
v___x_2081_ = lean_apply_1(v_filterFn_2068_, v_head_2073_);
v___x_2082_ = lean_unbox(v___x_2081_);
switch(v___x_2082_)
{
case 0:
{
lean_object* v___x_2083_; lean_object* v___x_2085_; 
lean_inc(v_head_2073_);
v___x_2083_ = l_Lean_MessageLog_add(v_head_2073_, v_fst_2076_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___x_2083_);
v___x_2085_ = v___x_2079_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v___x_2083_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v_snd_2077_);
v___x_2085_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
v_as_x27_2069_ = v_tail_2075_;
v_b_2070_ = v___x_2085_;
goto _start;
}
}
case 1:
{
lean_object* v___x_2089_; 
if (v_isShared_2080_ == 0)
{
v___x_2089_ = v___x_2079_;
goto v_reusejp_2088_;
}
else
{
lean_object* v_reuseFailAlloc_2091_; 
v_reuseFailAlloc_2091_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2091_, 0, v_fst_2076_);
lean_ctor_set(v_reuseFailAlloc_2091_, 1, v_snd_2077_);
v___x_2089_ = v_reuseFailAlloc_2091_;
goto v_reusejp_2088_;
}
v_reusejp_2088_:
{
v_as_x27_2069_ = v_tail_2075_;
v_b_2070_ = v___x_2089_;
goto _start;
}
}
default: 
{
lean_object* v___x_2092_; lean_object* v___x_2094_; 
lean_inc(v_head_2073_);
v___x_2092_ = l_Lean_MessageLog_add(v_head_2073_, v_snd_2077_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 1, v___x_2092_);
v___x_2094_ = v___x_2079_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_fst_2076_);
lean_ctor_set(v_reuseFailAlloc_2096_, 1, v___x_2092_);
v___x_2094_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
v_as_x27_2069_ = v_tail_2075_;
v_b_2070_ = v___x_2094_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_tail_2098_; lean_object* v_fst_2099_; lean_object* v_snd_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2108_; 
v_tail_2098_ = lean_ctor_get(v_as_x27_2069_, 1);
v_fst_2099_ = lean_ctor_get(v_b_2070_, 0);
v_snd_2100_ = lean_ctor_get(v_b_2070_, 1);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_b_2070_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2102_ = v_b_2070_;
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_snd_2100_);
lean_inc(v_fst_2099_);
lean_dec(v_b_2070_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2108_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_fst_2099_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v_snd_2100_);
v___x_2105_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
v_as_x27_2069_ = v_tail_2098_;
v_b_2070_ = v___x_2105_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2072_; 
lean_dec_ref(v_filterFn_2068_);
v___x_2072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2072_, 0, v_b_2070_);
return v___x_2072_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg___boxed(lean_object* v_filterFn_2109_, lean_object* v_as_x27_2110_, lean_object* v_b_2111_, lean_object* v___y_2112_){
_start:
{
lean_object* v_res_2113_; 
v_res_2113_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_2109_, v_as_x27_2110_, v_b_2111_);
lean_dec(v_as_x27_2110_);
return v_res_2113_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(lean_object* v_s_2114_, lean_object* v_a_2115_, uint8_t v_b_2116_){
_start:
{
uint8_t v___x_2117_; 
v___x_2117_ = 0;
switch(lean_obj_tag(v_a_2115_))
{
case 0:
{
lean_object* v_pos_2118_; lean_object* v_startInclusive_2119_; lean_object* v_endExclusive_2120_; lean_object* v___x_2121_; uint8_t v_decide_2122_; 
v_pos_2118_ = lean_ctor_get(v_a_2115_, 0);
lean_inc(v_pos_2118_);
lean_dec_ref_known(v_a_2115_, 1);
v_startInclusive_2119_ = lean_ctor_get(v_s_2114_, 1);
v_endExclusive_2120_ = lean_ctor_get(v_s_2114_, 2);
v___x_2121_ = lean_nat_sub(v_endExclusive_2120_, v_startInclusive_2119_);
v_decide_2122_ = lean_nat_dec_eq(v_pos_2118_, v___x_2121_);
lean_dec(v___x_2121_);
lean_dec(v_pos_2118_);
if (v_decide_2122_ == 0)
{
uint8_t v___x_2123_; 
v___x_2123_ = 1;
return v___x_2123_;
}
else
{
return v_decide_2122_;
}
}
case 1:
{
lean_object* v_pos_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2137_; 
v_pos_2124_ = lean_ctor_get(v_a_2115_, 0);
v_isSharedCheck_2137_ = !lean_is_exclusive(v_a_2115_);
if (v_isSharedCheck_2137_ == 0)
{
v___x_2126_ = v_a_2115_;
v_isShared_2127_ = v_isSharedCheck_2137_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_pos_2124_);
lean_dec(v_a_2115_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2137_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v_str_2128_; lean_object* v_startInclusive_2129_; lean_object* v___x_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2134_; 
v_str_2128_ = lean_ctor_get(v_s_2114_, 0);
v_startInclusive_2129_ = lean_ctor_get(v_s_2114_, 1);
v___x_2130_ = lean_nat_add(v_startInclusive_2129_, v_pos_2124_);
lean_dec(v_pos_2124_);
v___x_2131_ = lean_string_utf8_next_fast(v_str_2128_, v___x_2130_);
lean_dec(v___x_2130_);
v___x_2132_ = lean_nat_sub(v___x_2131_, v_startInclusive_2129_);
if (v_isShared_2127_ == 0)
{
lean_ctor_set_tag(v___x_2126_, 0);
lean_ctor_set(v___x_2126_, 0, v___x_2132_);
v___x_2134_ = v___x_2126_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2136_; 
v_reuseFailAlloc_2136_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2136_, 0, v___x_2132_);
v___x_2134_ = v_reuseFailAlloc_2136_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
v_a_2115_ = v___x_2134_;
v_b_2116_ = v___x_2117_;
goto _start;
}
}
}
case 2:
{
lean_object* v_needle_2138_; lean_object* v_table_2139_; lean_object* v_stackPos_2140_; lean_object* v_needlePos_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2194_; 
v_needle_2138_ = lean_ctor_get(v_a_2115_, 0);
v_table_2139_ = lean_ctor_get(v_a_2115_, 1);
v_stackPos_2140_ = lean_ctor_get(v_a_2115_, 2);
v_needlePos_2141_ = lean_ctor_get(v_a_2115_, 3);
v_isSharedCheck_2194_ = !lean_is_exclusive(v_a_2115_);
if (v_isSharedCheck_2194_ == 0)
{
v___x_2143_ = v_a_2115_;
v_isShared_2144_ = v_isSharedCheck_2194_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_needlePos_2141_);
lean_inc(v_stackPos_2140_);
lean_inc(v_table_2139_);
lean_inc(v_needle_2138_);
lean_dec(v_a_2115_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2194_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v_str_2145_; lean_object* v_startInclusive_2146_; lean_object* v_endExclusive_2147_; lean_object* v_str_2148_; lean_object* v_startInclusive_2149_; lean_object* v_endExclusive_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; 
v_str_2145_ = lean_ctor_get(v_needle_2138_, 0);
v_startInclusive_2146_ = lean_ctor_get(v_needle_2138_, 1);
v_endExclusive_2147_ = lean_ctor_get(v_needle_2138_, 2);
v_str_2148_ = lean_ctor_get(v_s_2114_, 0);
v_startInclusive_2149_ = lean_ctor_get(v_s_2114_, 1);
v_endExclusive_2150_ = lean_ctor_get(v_s_2114_, 2);
v___x_2151_ = lean_nat_sub(v_stackPos_2140_, v_needlePos_2141_);
v___x_2152_ = lean_nat_sub(v_endExclusive_2147_, v_startInclusive_2146_);
v___x_2153_ = lean_nat_add(v___x_2151_, v___x_2152_);
v___x_2154_ = lean_nat_sub(v_endExclusive_2150_, v_startInclusive_2149_);
v___x_2155_ = lean_nat_dec_le(v___x_2153_, v___x_2154_);
lean_dec(v___x_2153_);
if (v___x_2155_ == 0)
{
uint8_t v___x_2156_; 
lean_dec(v___x_2152_);
lean_del_object(v___x_2143_);
lean_dec(v_needlePos_2141_);
lean_dec(v_stackPos_2140_);
lean_dec_ref(v_table_2139_);
lean_dec_ref(v_needle_2138_);
v___x_2156_ = lean_nat_dec_lt(v___x_2151_, v___x_2154_);
lean_dec(v___x_2154_);
lean_dec(v___x_2151_);
if (v___x_2156_ == 0)
{
return v_b_2116_;
}
else
{
lean_object* v___x_2157_; 
v___x_2157_ = lean_box(3);
v_a_2115_ = v___x_2157_;
v_b_2116_ = v___x_2117_;
goto _start;
}
}
else
{
lean_object* v___x_2159_; uint8_t v_stackByte_2160_; lean_object* v___x_2161_; uint8_t v_patByte_2162_; uint8_t v___x_2163_; 
lean_dec(v___x_2154_);
lean_dec(v___x_2151_);
v___x_2159_ = lean_nat_add(v_startInclusive_2149_, v_stackPos_2140_);
v_stackByte_2160_ = lean_string_get_byte_fast(v_str_2148_, v___x_2159_);
v___x_2161_ = lean_nat_add(v_startInclusive_2146_, v_needlePos_2141_);
v_patByte_2162_ = lean_string_get_byte_fast(v_str_2145_, v___x_2161_);
v___x_2163_ = lean_uint8_dec_eq(v_stackByte_2160_, v_patByte_2162_);
if (v___x_2163_ == 0)
{
lean_object* v___x_2164_; uint8_t v_decide_2165_; 
lean_dec(v___x_2152_);
v___x_2164_ = lean_unsigned_to_nat(0u);
v_decide_2165_ = lean_nat_dec_eq(v_needlePos_2141_, v___x_2164_);
if (v_decide_2165_ == 0)
{
lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v_newNeedlePos_2168_; uint8_t v___x_2169_; 
v___x_2166_ = lean_unsigned_to_nat(1u);
v___x_2167_ = lean_nat_sub(v_needlePos_2141_, v___x_2166_);
lean_dec(v_needlePos_2141_);
v_newNeedlePos_2168_ = lean_array_fget_borrowed(v_table_2139_, v___x_2167_);
lean_dec(v___x_2167_);
v___x_2169_ = lean_nat_dec_eq(v_newNeedlePos_2168_, v___x_2164_);
if (v___x_2169_ == 0)
{
lean_object* v___x_2171_; 
lean_inc(v_newNeedlePos_2168_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 3, v_newNeedlePos_2168_);
v___x_2171_ = v___x_2143_;
goto v_reusejp_2170_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_needle_2138_);
lean_ctor_set(v_reuseFailAlloc_2173_, 1, v_table_2139_);
lean_ctor_set(v_reuseFailAlloc_2173_, 2, v_stackPos_2140_);
lean_ctor_set(v_reuseFailAlloc_2173_, 3, v_newNeedlePos_2168_);
v___x_2171_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2170_;
}
v_reusejp_2170_:
{
v_a_2115_ = v___x_2171_;
v_b_2116_ = v___x_2117_;
goto _start;
}
}
else
{
lean_object* v_nextStackPos_2174_; lean_object* v___x_2176_; 
v_nextStackPos_2174_ = l_String_Slice_posGE___redArg(v_s_2114_, v_stackPos_2140_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 3, v___x_2164_);
lean_ctor_set(v___x_2143_, 2, v_nextStackPos_2174_);
v___x_2176_ = v___x_2143_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2178_; 
v_reuseFailAlloc_2178_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2178_, 0, v_needle_2138_);
lean_ctor_set(v_reuseFailAlloc_2178_, 1, v_table_2139_);
lean_ctor_set(v_reuseFailAlloc_2178_, 2, v_nextStackPos_2174_);
lean_ctor_set(v_reuseFailAlloc_2178_, 3, v___x_2164_);
v___x_2176_ = v_reuseFailAlloc_2178_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
v_a_2115_ = v___x_2176_;
v_b_2116_ = v___x_2117_;
goto _start;
}
}
}
else
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v_nextStackPos_2181_; lean_object* v___x_2183_; 
lean_dec(v_needlePos_2141_);
v___x_2179_ = lean_unsigned_to_nat(1u);
v___x_2180_ = lean_nat_add(v_stackPos_2140_, v___x_2179_);
lean_dec(v_stackPos_2140_);
v_nextStackPos_2181_ = l_String_Slice_posGE___redArg(v_s_2114_, v___x_2180_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 3, v___x_2164_);
lean_ctor_set(v___x_2143_, 2, v_nextStackPos_2181_);
v___x_2183_ = v___x_2143_;
goto v_reusejp_2182_;
}
else
{
lean_object* v_reuseFailAlloc_2185_; 
v_reuseFailAlloc_2185_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2185_, 0, v_needle_2138_);
lean_ctor_set(v_reuseFailAlloc_2185_, 1, v_table_2139_);
lean_ctor_set(v_reuseFailAlloc_2185_, 2, v_nextStackPos_2181_);
lean_ctor_set(v_reuseFailAlloc_2185_, 3, v___x_2164_);
v___x_2183_ = v_reuseFailAlloc_2185_;
goto v_reusejp_2182_;
}
v_reusejp_2182_:
{
v_a_2115_ = v___x_2183_;
v_b_2116_ = v___x_2117_;
goto _start;
}
}
}
else
{
lean_object* v___x_2186_; lean_object* v_nextNeedlePos_2187_; uint8_t v_decide_2188_; 
v___x_2186_ = lean_unsigned_to_nat(1u);
v_nextNeedlePos_2187_ = lean_nat_add(v_needlePos_2141_, v___x_2186_);
lean_dec(v_needlePos_2141_);
v_decide_2188_ = lean_nat_dec_eq(v_nextNeedlePos_2187_, v___x_2152_);
lean_dec(v___x_2152_);
if (v_decide_2188_ == 0)
{
lean_object* v_nextStackPos_2189_; lean_object* v___x_2191_; 
v_nextStackPos_2189_ = lean_nat_add(v_stackPos_2140_, v___x_2186_);
lean_dec(v_stackPos_2140_);
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 3, v_nextNeedlePos_2187_);
lean_ctor_set(v___x_2143_, 2, v_nextStackPos_2189_);
v___x_2191_ = v___x_2143_;
goto v_reusejp_2190_;
}
else
{
lean_object* v_reuseFailAlloc_2193_; 
v_reuseFailAlloc_2193_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2193_, 0, v_needle_2138_);
lean_ctor_set(v_reuseFailAlloc_2193_, 1, v_table_2139_);
lean_ctor_set(v_reuseFailAlloc_2193_, 2, v_nextStackPos_2189_);
lean_ctor_set(v_reuseFailAlloc_2193_, 3, v_nextNeedlePos_2187_);
v___x_2191_ = v_reuseFailAlloc_2193_;
goto v_reusejp_2190_;
}
v_reusejp_2190_:
{
v_a_2115_ = v___x_2191_;
goto _start;
}
}
else
{
lean_dec(v_nextNeedlePos_2187_);
lean_del_object(v___x_2143_);
lean_dec(v_stackPos_2140_);
lean_dec_ref(v_table_2139_);
lean_dec_ref(v_needle_2138_);
return v_decide_2188_;
}
}
}
}
}
default: 
{
return v_b_2116_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg___boxed(lean_object* v_s_2195_, lean_object* v_a_2196_, lean_object* v_b_2197_){
_start:
{
uint8_t v_b_boxed_2198_; uint8_t v_res_2199_; lean_object* v_r_2200_; 
v_b_boxed_2198_ = lean_unbox(v_b_2197_);
v_res_2199_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2195_, v_a_2196_, v_b_boxed_2198_);
lean_dec_ref(v_s_2195_);
v_r_2200_ = lean_box(v_res_2199_);
return v_r_2200_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(lean_object* v___x_2203_, lean_object* v_s_2204_){
_start:
{
lean_object* v___y_2206_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2209_ = lean_unsigned_to_nat(0u);
v___x_2210_ = lean_string_utf8_byte_size(v___x_2203_);
v___x_2211_ = lean_nat_dec_eq(v___x_2210_, v___x_2209_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; 
v___x_2212_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2203_);
lean_ctor_set(v___x_2212_, 1, v___x_2209_);
lean_ctor_set(v___x_2212_, 2, v___x_2210_);
v___x_2213_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_2212_);
v___x_2214_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_2214_, 0, v___x_2212_);
lean_ctor_set(v___x_2214_, 1, v___x_2213_);
lean_ctor_set(v___x_2214_, 2, v___x_2209_);
lean_ctor_set(v___x_2214_, 3, v___x_2209_);
v___y_2206_ = v___x_2214_;
goto v___jp_2205_;
}
else
{
lean_object* v___x_2215_; 
lean_dec_ref(v___x_2203_);
v___x_2215_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___closed__0));
v___y_2206_ = v___x_2215_;
goto v___jp_2205_;
}
v___jp_2205_:
{
uint8_t v___x_2207_; uint8_t v___x_2208_; 
v___x_2207_ = 0;
v___x_2208_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_2204_, v___y_2206_, v___x_2207_);
return v___x_2208_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9___boxed(lean_object* v___x_2216_, lean_object* v_s_2217_){
_start:
{
uint8_t v_res_2218_; lean_object* v_r_2219_; 
v_res_2218_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_2216_, v_s_2217_);
lean_dec_ref(v_s_2217_);
v_r_2219_ = lean_box(v_res_2218_);
return v_r_2219_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(uint8_t v_suppressElabErrors_2220_, lean_object* v_x_2221_){
_start:
{
if (lean_obj_tag(v_x_2221_) == 1)
{
lean_object* v_pre_2222_; 
v_pre_2222_ = lean_ctor_get(v_x_2221_, 0);
if (lean_obj_tag(v_pre_2222_) == 0)
{
lean_object* v_str_2223_; lean_object* v___x_2224_; uint8_t v___x_2225_; 
v_str_2223_ = lean_ctor_get(v_x_2221_, 1);
v___x_2224_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterSeverity___redArg___closed__2));
v___x_2225_ = lean_string_dec_eq(v_str_2223_, v___x_2224_);
if (v___x_2225_ == 0)
{
return v___x_2225_;
}
else
{
return v_suppressElabErrors_2220_;
}
}
else
{
uint8_t v___x_2226_; 
v___x_2226_ = 0;
return v___x_2226_;
}
}
else
{
uint8_t v___x_2227_; 
v___x_2227_ = 0;
return v___x_2227_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed(lean_object* v_suppressElabErrors_2228_, lean_object* v_x_2229_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2230_; uint8_t v_res_2231_; lean_object* v_r_2232_; 
v_suppressElabErrors_boxed_2230_ = lean_unbox(v_suppressElabErrors_2228_);
v_res_2231_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0(v_suppressElabErrors_boxed_2230_, v_x_2229_);
lean_dec(v_x_2229_);
v_r_2232_ = lean_box(v_res_2231_);
return v_r_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(lean_object* v_ref_2233_, lean_object* v_msgData_2234_, uint8_t v_severity_2235_, uint8_t v_isSilent_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v___y_2241_; uint8_t v___y_2242_; lean_object* v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; uint8_t v___y_2246_; lean_object* v___y_2247_; lean_object* v___y_2248_; uint8_t v___y_2306_; lean_object* v___y_2307_; uint8_t v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2332_; uint8_t v___y_2333_; uint8_t v___y_2334_; lean_object* v___y_2335_; uint8_t v___y_2339_; uint8_t v___y_2340_; uint8_t v___x_2355_; uint8_t v___y_2357_; uint8_t v___x_2367_; 
v___x_2355_ = 2;
v___x_2367_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2235_, v___x_2355_);
if (v___x_2367_ == 0)
{
v___y_2357_ = v___x_2367_;
goto v___jp_2356_;
}
else
{
uint8_t v___x_2368_; 
lean_inc_ref(v_msgData_2234_);
v___x_2368_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2234_);
if (v___x_2368_ == 0)
{
v___y_2357_ = v___x_2368_;
goto v___jp_2356_;
}
else
{
lean_object* v___x_2369_; lean_object* v___x_2370_; 
lean_dec_ref(v_msgData_2234_);
v___x_2369_ = lean_box(0);
v___x_2370_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2369_);
return v___x_2370_;
}
}
v___jp_2240_:
{
lean_object* v___x_2249_; 
v___x_2249_ = l_Lean_Elab_Command_getScope___redArg(v___y_2248_);
if (lean_ptr_tag(v___x_2249_) == 0)
{
lean_object* v_a_2250_; lean_object* v_currNamespace_2251_; lean_object* v___x_2252_; 
v_a_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc(v_a_2250_);
lean_dec_ref_known(v___x_2249_, 1);
v_currNamespace_2251_ = lean_ctor_get(v_a_2250_, 2);
lean_inc(v_currNamespace_2251_);
lean_dec(v_a_2250_);
v___x_2252_ = l_Lean_Elab_Command_getScope___redArg(v___y_2248_);
if (lean_ptr_tag(v___x_2252_) == 0)
{
lean_object* v_a_2253_; lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2288_; 
v_a_2253_ = lean_ctor_get(v___x_2252_, 0);
v_isSharedCheck_2288_ = !lean_is_exclusive(v___x_2252_);
if (v_isSharedCheck_2288_ == 0)
{
v___x_2255_ = v___x_2252_;
v_isShared_2256_ = v_isSharedCheck_2288_;
goto v_resetjp_2254_;
}
else
{
lean_inc(v_a_2253_);
lean_dec(v___x_2252_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2288_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v_openDecls_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v_env_2262_; lean_object* v_messages_2263_; lean_object* v_scopes_2264_; lean_object* v_usedQuotCtxts_2265_; lean_object* v_nextMacroScope_2266_; lean_object* v_maxRecDepth_2267_; lean_object* v_ngen_2268_; lean_object* v_auxDeclNGen_2269_; lean_object* v_infoState_2270_; lean_object* v_traceState_2271_; lean_object* v_snapshotTasks_2272_; lean_object* v_prevLinterStates_2273_; lean_object* v_codeQualityEntryTasks_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2287_; 
v_openDecls_2257_ = lean_ctor_get(v_a_2253_, 3);
lean_inc(v_openDecls_2257_);
lean_dec(v_a_2253_);
v___x_2258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2258_, 0, v_currNamespace_2251_);
lean_ctor_set(v___x_2258_, 1, v_openDecls_2257_);
v___x_2259_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2259_, 0, v___x_2258_);
lean_ctor_set(v___x_2259_, 1, v___y_2241_);
lean_inc_ref(v___y_2245_);
lean_inc_ref(v___y_2247_);
v___x_2260_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2260_, 0, v___y_2247_);
lean_ctor_set(v___x_2260_, 1, v___y_2243_);
lean_ctor_set(v___x_2260_, 2, v___y_2244_);
lean_ctor_set(v___x_2260_, 3, v___y_2245_);
lean_ctor_set(v___x_2260_, 4, v___x_2259_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*5, v___y_2246_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*5 + 1, v___y_2242_);
lean_ctor_set_uint8(v___x_2260_, sizeof(void*)*5 + 2, v_isSilent_2236_);
v___x_2261_ = lean_st_ref_take(v___y_2248_);
v_env_2262_ = lean_ctor_get(v___x_2261_, 0);
v_messages_2263_ = lean_ctor_get(v___x_2261_, 1);
v_scopes_2264_ = lean_ctor_get(v___x_2261_, 2);
v_usedQuotCtxts_2265_ = lean_ctor_get(v___x_2261_, 3);
v_nextMacroScope_2266_ = lean_ctor_get(v___x_2261_, 4);
v_maxRecDepth_2267_ = lean_ctor_get(v___x_2261_, 5);
v_ngen_2268_ = lean_ctor_get(v___x_2261_, 6);
v_auxDeclNGen_2269_ = lean_ctor_get(v___x_2261_, 7);
v_infoState_2270_ = lean_ctor_get(v___x_2261_, 8);
v_traceState_2271_ = lean_ctor_get(v___x_2261_, 9);
v_snapshotTasks_2272_ = lean_ctor_get(v___x_2261_, 10);
v_prevLinterStates_2273_ = lean_ctor_get(v___x_2261_, 11);
v_codeQualityEntryTasks_2274_ = lean_ctor_get(v___x_2261_, 12);
v_isSharedCheck_2287_ = !lean_is_exclusive(v___x_2261_);
if (v_isSharedCheck_2287_ == 0)
{
v___x_2276_ = v___x_2261_;
v_isShared_2277_ = v_isSharedCheck_2287_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2274_);
lean_inc(v_prevLinterStates_2273_);
lean_inc(v_snapshotTasks_2272_);
lean_inc(v_traceState_2271_);
lean_inc(v_infoState_2270_);
lean_inc(v_auxDeclNGen_2269_);
lean_inc(v_ngen_2268_);
lean_inc(v_maxRecDepth_2267_);
lean_inc(v_nextMacroScope_2266_);
lean_inc(v_usedQuotCtxts_2265_);
lean_inc(v_scopes_2264_);
lean_inc(v_messages_2263_);
lean_inc(v_env_2262_);
lean_dec(v___x_2261_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2287_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2281_; 
v___x_2278_ = lean_box(0);
v___x_2279_ = l_Lean_MessageLog_add(v___x_2260_, v_messages_2263_);
if (v_isShared_2277_ == 0)
{
lean_ctor_set(v___x_2276_, 1, v___x_2279_);
v___x_2281_ = v___x_2276_;
goto v_reusejp_2280_;
}
else
{
lean_object* v_reuseFailAlloc_2286_; 
v_reuseFailAlloc_2286_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2286_, 0, v_env_2262_);
lean_ctor_set(v_reuseFailAlloc_2286_, 1, v___x_2279_);
lean_ctor_set(v_reuseFailAlloc_2286_, 2, v_scopes_2264_);
lean_ctor_set(v_reuseFailAlloc_2286_, 3, v_usedQuotCtxts_2265_);
lean_ctor_set(v_reuseFailAlloc_2286_, 4, v_nextMacroScope_2266_);
lean_ctor_set(v_reuseFailAlloc_2286_, 5, v_maxRecDepth_2267_);
lean_ctor_set(v_reuseFailAlloc_2286_, 6, v_ngen_2268_);
lean_ctor_set(v_reuseFailAlloc_2286_, 7, v_auxDeclNGen_2269_);
lean_ctor_set(v_reuseFailAlloc_2286_, 8, v_infoState_2270_);
lean_ctor_set(v_reuseFailAlloc_2286_, 9, v_traceState_2271_);
lean_ctor_set(v_reuseFailAlloc_2286_, 10, v_snapshotTasks_2272_);
lean_ctor_set(v_reuseFailAlloc_2286_, 11, v_prevLinterStates_2273_);
lean_ctor_set(v_reuseFailAlloc_2286_, 12, v_codeQualityEntryTasks_2274_);
v___x_2281_ = v_reuseFailAlloc_2286_;
goto v_reusejp_2280_;
}
v_reusejp_2280_:
{
lean_object* v___x_2282_; lean_object* v___x_2284_; 
v___x_2282_ = lean_st_ref_put(v___y_2248_, v___x_2281_);
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 0, v___x_2278_);
v___x_2284_ = v___x_2255_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2285_; 
v_reuseFailAlloc_2285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2285_, 0, v___x_2278_);
v___x_2284_ = v_reuseFailAlloc_2285_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
return v___x_2284_;
}
}
}
}
}
else
{
lean_object* v_a_2289_; lean_object* v___x_2291_; uint8_t v_isShared_2292_; uint8_t v_isSharedCheck_2296_; 
lean_dec(v_currNamespace_2251_);
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec_ref(v___y_2241_);
v_a_2289_ = lean_ctor_get(v___x_2252_, 0);
v_isSharedCheck_2296_ = !lean_is_exclusive(v___x_2252_);
if (v_isSharedCheck_2296_ == 0)
{
v___x_2291_ = v___x_2252_;
v_isShared_2292_ = v_isSharedCheck_2296_;
goto v_resetjp_2290_;
}
else
{
lean_inc(v_a_2289_);
lean_dec(v___x_2252_);
v___x_2291_ = lean_box(0);
v_isShared_2292_ = v_isSharedCheck_2296_;
goto v_resetjp_2290_;
}
v_resetjp_2290_:
{
lean_object* v___x_2294_; 
if (v_isShared_2292_ == 0)
{
v___x_2294_ = v___x_2291_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2295_; 
v_reuseFailAlloc_2295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2295_, 0, v_a_2289_);
v___x_2294_ = v_reuseFailAlloc_2295_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
return v___x_2294_;
}
}
}
}
else
{
lean_object* v_a_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2304_; 
lean_dec(v___y_2244_);
lean_dec_ref(v___y_2243_);
lean_dec_ref(v___y_2241_);
v_a_2297_ = lean_ctor_get(v___x_2249_, 0);
v_isSharedCheck_2304_ = !lean_is_exclusive(v___x_2249_);
if (v_isSharedCheck_2304_ == 0)
{
v___x_2299_ = v___x_2249_;
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_a_2297_);
lean_dec(v___x_2249_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2304_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
lean_object* v___x_2302_; 
if (v_isShared_2300_ == 0)
{
v___x_2302_ = v___x_2299_;
goto v_reusejp_2301_;
}
else
{
lean_object* v_reuseFailAlloc_2303_; 
v_reuseFailAlloc_2303_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2303_, 0, v_a_2297_);
v___x_2302_ = v_reuseFailAlloc_2303_;
goto v_reusejp_2301_;
}
v_reusejp_2301_:
{
return v___x_2302_;
}
}
}
}
v___jp_2305_:
{
lean_object* v_fileName_2310_; lean_object* v_fileMap_2311_; uint8_t v_suppressElabErrors_2312_; lean_object* v___x_2313_; lean_object* v___f_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v_a_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2330_; 
v_fileName_2310_ = lean_ctor_get(v___y_2237_, 0);
v_fileMap_2311_ = lean_ctor_get(v___y_2237_, 1);
v_suppressElabErrors_2312_ = lean_ctor_get_uint8(v___y_2237_, sizeof(void*)*10);
v___x_2313_ = lean_box(v_suppressElabErrors_2312_);
v___f_2314_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2314_, 0, v___x_2313_);
v___x_2315_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2234_);
v___x_2316_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v___x_2315_, v___y_2238_);
v_a_2317_ = lean_ctor_get(v___x_2316_, 0);
v_isSharedCheck_2330_ = !lean_is_exclusive(v___x_2316_);
if (v_isSharedCheck_2330_ == 0)
{
v___x_2319_ = v___x_2316_;
v_isShared_2320_ = v_isSharedCheck_2330_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_a_2317_);
lean_dec(v___x_2316_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2330_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; 
lean_inc_ref_n(v_fileMap_2311_, 2);
v___x_2321_ = l_Lean_FileMap_toPosition(v_fileMap_2311_, v___y_2307_);
lean_dec(v___y_2307_);
v___x_2322_ = l_Lean_FileMap_toPosition(v_fileMap_2311_, v___y_2309_);
lean_dec(v___y_2309_);
v___x_2323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2323_, 0, v___x_2322_);
v___x_2324_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
if (v_suppressElabErrors_2312_ == 0)
{
lean_del_object(v___x_2319_);
lean_dec_ref(v___f_2314_);
v___y_2241_ = v_a_2317_;
v___y_2242_ = v___y_2306_;
v___y_2243_ = v___x_2321_;
v___y_2244_ = v___x_2323_;
v___y_2245_ = v___x_2324_;
v___y_2246_ = v___y_2308_;
v___y_2247_ = v_fileName_2310_;
v___y_2248_ = v___y_2238_;
goto v___jp_2240_;
}
else
{
uint8_t v___x_2325_; 
lean_inc(v_a_2317_);
v___x_2325_ = l_Lean_MessageData_hasTag(v___f_2314_, v_a_2317_);
if (v___x_2325_ == 0)
{
lean_object* v___x_2326_; lean_object* v___x_2328_; 
lean_dec_ref_known(v___x_2323_, 1);
lean_dec_ref(v___x_2321_);
lean_dec(v_a_2317_);
v___x_2326_ = lean_box(0);
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 0, v___x_2326_);
v___x_2328_ = v___x_2319_;
goto v_reusejp_2327_;
}
else
{
lean_object* v_reuseFailAlloc_2329_; 
v_reuseFailAlloc_2329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2329_, 0, v___x_2326_);
v___x_2328_ = v_reuseFailAlloc_2329_;
goto v_reusejp_2327_;
}
v_reusejp_2327_:
{
return v___x_2328_;
}
}
else
{
lean_del_object(v___x_2319_);
v___y_2241_ = v_a_2317_;
v___y_2242_ = v___y_2306_;
v___y_2243_ = v___x_2321_;
v___y_2244_ = v___x_2323_;
v___y_2245_ = v___x_2324_;
v___y_2246_ = v___y_2308_;
v___y_2247_ = v_fileName_2310_;
v___y_2248_ = v___y_2238_;
goto v___jp_2240_;
}
}
}
}
v___jp_2331_:
{
lean_object* v___x_2336_; 
v___x_2336_ = l_Lean_Syntax_getTailPos_x3f(v___y_2332_, v___y_2334_);
lean_dec(v___y_2332_);
if (!lean_is_scalar(v___x_2336_))
{
lean_object* v_val_2337_; 
v_val_2337_ = lean_ctor_get(v___x_2336_, 0);
lean_inc(v_val_2337_);
lean_dec_ref_known(v___x_2336_, 1);
v___y_2306_ = v___y_2333_;
v___y_2307_ = v___y_2335_;
v___y_2308_ = v___y_2334_;
v___y_2309_ = v_val_2337_;
goto v___jp_2305_;
}
else
{
lean_inc(v___y_2335_);
v___y_2306_ = v___y_2333_;
v___y_2307_ = v___y_2335_;
v___y_2308_ = v___y_2334_;
v___y_2309_ = v___y_2335_;
goto v___jp_2305_;
}
}
v___jp_2338_:
{
lean_object* v___x_2341_; 
v___x_2341_ = l_Lean_Elab_Command_getRef___redArg(v___y_2237_);
if (lean_ptr_tag(v___x_2341_) == 0)
{
lean_object* v_a_2342_; lean_object* v_ref_2343_; lean_object* v___x_2344_; 
v_a_2342_ = lean_ctor_get(v___x_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v___x_2341_, 1);
v_ref_2343_ = l_Lean_replaceRef(v_ref_2233_, v_a_2342_);
lean_dec(v_a_2342_);
v___x_2344_ = l_Lean_Syntax_getPos_x3f(v_ref_2343_, v___y_2339_);
if (!lean_is_scalar(v___x_2344_))
{
lean_object* v_val_2346_; 
v_val_2346_ = lean_ctor_get(v___x_2344_, 0);
lean_inc(v_val_2346_);
lean_dec_ref_known(v___x_2344_, 1);
v___y_2332_ = v_ref_2343_;
v___y_2333_ = v___y_2340_;
v___y_2334_ = v___y_2339_;
v___y_2335_ = v_val_2346_;
goto v___jp_2331_;
}
else
{
lean_object* v___x_2345_; 
v___x_2345_ = lean_unsigned_to_nat(0u);
v___y_2332_ = v_ref_2343_;
v___y_2333_ = v___y_2340_;
v___y_2334_ = v___y_2339_;
v___y_2335_ = v___x_2345_;
goto v___jp_2331_;
}
}
else
{
lean_object* v_a_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2354_; 
lean_dec_ref(v_msgData_2234_);
v_a_2347_ = lean_ctor_get(v___x_2341_, 0);
v_isSharedCheck_2354_ = !lean_is_exclusive(v___x_2341_);
if (v_isSharedCheck_2354_ == 0)
{
v___x_2349_ = v___x_2341_;
v_isShared_2350_ = v_isSharedCheck_2354_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_a_2347_);
lean_dec(v___x_2341_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2354_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v___x_2352_; 
if (v_isShared_2350_ == 0)
{
v___x_2352_ = v___x_2349_;
goto v_reusejp_2351_;
}
else
{
lean_object* v_reuseFailAlloc_2353_; 
v_reuseFailAlloc_2353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2353_, 0, v_a_2347_);
v___x_2352_ = v_reuseFailAlloc_2353_;
goto v_reusejp_2351_;
}
v_reusejp_2351_:
{
return v___x_2352_;
}
}
}
}
v___jp_2356_:
{
lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v_scopes_2360_; lean_object* v___x_2361_; lean_object* v_opts_2362_; uint8_t v___x_2363_; uint8_t v___x_2364_; 
v___x_2358_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2359_ = lean_st_ref_get(v___y_2238_);
v_scopes_2360_ = lean_ctor_get(v___x_2359_, 2);
lean_inc(v_scopes_2360_);
lean_dec(v___x_2359_);
v___x_2361_ = l_List_head_x21___redArg(v___x_2358_, v_scopes_2360_);
lean_dec(v_scopes_2360_);
v_opts_2362_ = lean_ctor_get(v___x_2361_, 1);
lean_inc_ref(v_opts_2362_);
lean_dec(v___x_2361_);
v___x_2363_ = 1;
v___x_2364_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2235_, v___x_2363_);
if (v___x_2364_ == 0)
{
lean_dec_ref(v_opts_2362_);
v___y_2339_ = v___y_2357_;
v___y_2340_ = v_severity_2235_;
goto v___jp_2338_;
}
else
{
lean_object* v___x_2365_; uint8_t v___x_2366_; 
v___x_2365_ = l_Lean_warningAsError;
v___x_2366_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_2362_, v___x_2365_);
lean_dec_ref(v_opts_2362_);
if (v___x_2366_ == 0)
{
v___y_2339_ = v___y_2357_;
v___y_2340_ = v_severity_2235_;
goto v___jp_2338_;
}
else
{
v___y_2339_ = v___y_2357_;
v___y_2340_ = v___x_2355_;
goto v___jp_2338_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2___boxed(lean_object* v_ref_2371_, lean_object* v_msgData_2372_, lean_object* v_severity_2373_, lean_object* v_isSilent_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_){
_start:
{
uint8_t v_severity_boxed_2378_; uint8_t v_isSilent_boxed_2379_; lean_object* v_res_2380_; 
v_severity_boxed_2378_ = lean_unbox(v_severity_2373_);
v_isSilent_boxed_2379_ = lean_unbox(v_isSilent_2374_);
v_res_2380_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2371_, v_msgData_2372_, v_severity_boxed_2378_, v_isSilent_boxed_2379_, v___y_2375_, v___y_2376_);
lean_dec(v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec(v_ref_2371_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(lean_object* v_ref_2381_, lean_object* v_msgData_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
uint8_t v___x_2386_; uint8_t v___x_2387_; lean_object* v___x_2388_; 
v___x_2386_ = 2;
v___x_2387_ = 0;
v___x_2388_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_ref_2381_, v_msgData_2382_, v___x_2386_, v___x_2387_, v___y_2383_, v___y_2384_);
return v___x_2388_;
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2___boxed(lean_object* v_ref_2389_, lean_object* v_msgData_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_){
_start:
{
lean_object* v_res_2394_; 
v_res_2394_ = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v_ref_2389_, v_msgData_2390_, v___y_2391_, v___y_2392_);
lean_dec(v___y_2392_);
lean_dec_ref(v___y_2391_);
lean_dec(v_ref_2389_);
return v_res_2394_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(lean_object* v___x_2395_, lean_object* v___x_2396_, lean_object* v___x_2397_, lean_object* v_a_2398_, lean_object* v_b_2399_){
_start:
{
lean_object* v_it_2401_; lean_object* v_startInclusive_2402_; lean_object* v_endExclusive_2403_; 
if (!lean_is_scalar(v_a_2398_))
{
lean_object* v_currPos_2408_; lean_object* v_searcher_2409_; lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2438_; 
v_currPos_2408_ = lean_ctor_get(v_a_2398_, 0);
v_searcher_2409_ = lean_ctor_get(v_a_2398_, 1);
v_isSharedCheck_2438_ = !lean_is_exclusive(v_a_2398_);
if (v_isSharedCheck_2438_ == 0)
{
v___x_2411_ = v_a_2398_;
v_isShared_2412_ = v_isSharedCheck_2438_;
goto v_resetjp_2410_;
}
else
{
lean_inc(v_searcher_2409_);
lean_inc(v_currPos_2408_);
lean_dec(v_a_2398_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2438_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v_str_2413_; lean_object* v_startInclusive_2414_; lean_object* v_endExclusive_2415_; lean_object* v___x_2416_; uint8_t v_decide_2417_; 
v_str_2413_ = lean_ctor_get(v___x_2396_, 0);
v_startInclusive_2414_ = lean_ctor_get(v___x_2396_, 1);
v_endExclusive_2415_ = lean_ctor_get(v___x_2396_, 2);
v___x_2416_ = lean_nat_sub(v_endExclusive_2415_, v_startInclusive_2414_);
v_decide_2417_ = lean_nat_dec_eq(v_searcher_2409_, v___x_2416_);
lean_dec(v___x_2416_);
if (v_decide_2417_ == 0)
{
uint32_t v___x_2418_; lean_object* v___x_2419_; uint32_t v___x_2420_; uint8_t v___x_2421_; 
v___x_2418_ = 10;
v___x_2419_ = lean_nat_add(v_startInclusive_2414_, v_searcher_2409_);
v___x_2420_ = lean_string_utf8_get_fast(v_str_2413_, v___x_2419_);
v___x_2421_ = lean_uint32_dec_eq(v___x_2420_, v___x_2418_);
if (v___x_2421_ == 0)
{
lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2425_; 
lean_dec(v_searcher_2409_);
v___x_2422_ = lean_string_utf8_next_fast(v_str_2413_, v___x_2419_);
lean_dec(v___x_2419_);
v___x_2423_ = lean_nat_sub(v___x_2422_, v_startInclusive_2414_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 1, v___x_2423_);
v___x_2425_ = v___x_2411_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v_currPos_2408_);
lean_ctor_set(v_reuseFailAlloc_2427_, 1, v___x_2423_);
v___x_2425_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
v_a_2398_ = v___x_2425_;
goto _start;
}
}
else
{
lean_object* v___x_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v_slice_2431_; lean_object* v_nextIt_2433_; 
v___x_2428_ = lean_string_utf8_next_fast(v_str_2413_, v___x_2419_);
v___x_2429_ = lean_nat_sub(v___x_2428_, v___x_2419_);
lean_dec(v___x_2419_);
v___x_2430_ = lean_nat_add(v_searcher_2409_, v___x_2429_);
lean_dec(v___x_2429_);
v_slice_2431_ = l_String_Slice_subslice_x21(v___x_2396_, v_currPos_2408_, v_searcher_2409_);
lean_inc(v___x_2430_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 1, v___x_2430_);
lean_ctor_set(v___x_2411_, 0, v___x_2430_);
v_nextIt_2433_ = v___x_2411_;
goto v_reusejp_2432_;
}
else
{
lean_object* v_reuseFailAlloc_2436_; 
v_reuseFailAlloc_2436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2436_, 0, v___x_2430_);
lean_ctor_set(v_reuseFailAlloc_2436_, 1, v___x_2430_);
v_nextIt_2433_ = v_reuseFailAlloc_2436_;
goto v_reusejp_2432_;
}
v_reusejp_2432_:
{
lean_object* v_startInclusive_2434_; lean_object* v_endExclusive_2435_; 
v_startInclusive_2434_ = lean_ctor_get(v_slice_2431_, 0);
lean_inc(v_startInclusive_2434_);
v_endExclusive_2435_ = lean_ctor_get(v_slice_2431_, 1);
lean_inc(v_endExclusive_2435_);
lean_dec_ref(v_slice_2431_);
v_it_2401_ = v_nextIt_2433_;
v_startInclusive_2402_ = v_startInclusive_2434_;
v_endExclusive_2403_ = v_endExclusive_2435_;
goto v___jp_2400_;
}
}
}
else
{
lean_object* v___x_2437_; 
lean_del_object(v___x_2411_);
lean_dec(v_searcher_2409_);
v___x_2437_ = lean_box(1);
lean_inc(v___x_2397_);
v_it_2401_ = v___x_2437_;
v_startInclusive_2402_ = v_currPos_2408_;
v_endExclusive_2403_ = v___x_2397_;
goto v___jp_2400_;
}
}
}
else
{
lean_dec(v___x_2397_);
lean_dec_ref(v___x_2395_);
return v_b_2399_;
}
v___jp_2400_:
{
lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; 
lean_inc_ref(v___x_2395_);
v___x_2404_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2404_, 0, v___x_2395_);
lean_ctor_set(v___x_2404_, 1, v_startInclusive_2402_);
lean_ctor_set(v___x_2404_, 2, v_endExclusive_2403_);
v___x_2405_ = l_String_Slice_toString(v___x_2404_);
lean_dec_ref_known(v___x_2404_, 3);
v___x_2406_ = lean_array_push(v_b_2399_, v___x_2405_);
v_a_2398_ = v_it_2401_;
v_b_2399_ = v___x_2406_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg___boxed(lean_object* v___x_2439_, lean_object* v___x_2440_, lean_object* v___x_2441_, lean_object* v_a_2442_, lean_object* v_b_2443_){
_start:
{
lean_object* v_res_2444_; 
v_res_2444_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2439_, v___x_2440_, v___x_2441_, v_a_2442_, v_b_2443_);
lean_dec_ref(v___x_2440_);
return v_res_2444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(lean_object* v___x_2445_, lean_object* v___x_2446_, lean_object* v___x_2447_, lean_object* v_a_2448_, lean_object* v_b_2449_){
_start:
{
lean_object* v_it_2451_; lean_object* v_startInclusive_2452_; lean_object* v_endExclusive_2453_; 
if (!lean_is_scalar(v_a_2448_))
{
lean_object* v_currPos_2458_; lean_object* v_searcher_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2488_; 
v_currPos_2458_ = lean_ctor_get(v_a_2448_, 0);
v_searcher_2459_ = lean_ctor_get(v_a_2448_, 1);
v_isSharedCheck_2488_ = !lean_is_exclusive(v_a_2448_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2461_ = v_a_2448_;
v_isShared_2462_ = v_isSharedCheck_2488_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_searcher_2459_);
lean_inc(v_currPos_2458_);
lean_dec(v_a_2448_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2488_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v_str_2463_; lean_object* v_startInclusive_2464_; lean_object* v_endExclusive_2465_; lean_object* v___x_2466_; uint8_t v_decide_2467_; 
v_str_2463_ = lean_ctor_get(v___x_2446_, 0);
v_startInclusive_2464_ = lean_ctor_get(v___x_2446_, 1);
v_endExclusive_2465_ = lean_ctor_get(v___x_2446_, 2);
v___x_2466_ = lean_nat_sub(v_endExclusive_2465_, v_startInclusive_2464_);
v_decide_2467_ = lean_nat_dec_eq(v_searcher_2459_, v___x_2466_);
lean_dec(v___x_2466_);
if (v_decide_2467_ == 0)
{
lean_object* v___x_2468_; uint32_t v___x_2469_; uint32_t v___x_2470_; uint8_t v___x_2471_; 
v___x_2468_ = lean_nat_add(v_startInclusive_2464_, v_searcher_2459_);
v___x_2469_ = lean_string_utf8_get_fast(v_str_2463_, v___x_2468_);
v___x_2470_ = 10;
v___x_2471_ = lean_uint32_dec_eq(v___x_2469_, v___x_2470_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2475_; 
lean_dec(v_searcher_2459_);
v___x_2472_ = lean_string_utf8_next_fast(v_str_2463_, v___x_2468_);
lean_dec(v___x_2468_);
v___x_2473_ = lean_nat_sub(v___x_2472_, v_startInclusive_2464_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 1, v___x_2473_);
v___x_2475_ = v___x_2461_;
goto v_reusejp_2474_;
}
else
{
lean_object* v_reuseFailAlloc_2477_; 
v_reuseFailAlloc_2477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2477_, 0, v_currPos_2458_);
lean_ctor_set(v_reuseFailAlloc_2477_, 1, v___x_2473_);
v___x_2475_ = v_reuseFailAlloc_2477_;
goto v_reusejp_2474_;
}
v_reusejp_2474_:
{
lean_object* v___x_2476_; 
v___x_2476_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2445_, v___x_2446_, v___x_2447_, v___x_2475_, v_b_2449_);
return v___x_2476_;
}
}
else
{
lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v_slice_2481_; lean_object* v_nextIt_2483_; 
v___x_2478_ = lean_string_utf8_next_fast(v_str_2463_, v___x_2468_);
v___x_2479_ = lean_nat_sub(v___x_2478_, v___x_2468_);
lean_dec(v___x_2468_);
v___x_2480_ = lean_nat_add(v_searcher_2459_, v___x_2479_);
lean_dec(v___x_2479_);
v_slice_2481_ = l_String_Slice_subslice_x21(v___x_2446_, v_currPos_2458_, v_searcher_2459_);
lean_inc(v___x_2480_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 1, v___x_2480_);
lean_ctor_set(v___x_2461_, 0, v___x_2480_);
v_nextIt_2483_ = v___x_2461_;
goto v_reusejp_2482_;
}
else
{
lean_object* v_reuseFailAlloc_2486_; 
v_reuseFailAlloc_2486_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2486_, 0, v___x_2480_);
lean_ctor_set(v_reuseFailAlloc_2486_, 1, v___x_2480_);
v_nextIt_2483_ = v_reuseFailAlloc_2486_;
goto v_reusejp_2482_;
}
v_reusejp_2482_:
{
lean_object* v_startInclusive_2484_; lean_object* v_endExclusive_2485_; 
v_startInclusive_2484_ = lean_ctor_get(v_slice_2481_, 0);
lean_inc(v_startInclusive_2484_);
v_endExclusive_2485_ = lean_ctor_get(v_slice_2481_, 1);
lean_inc(v_endExclusive_2485_);
lean_dec_ref(v_slice_2481_);
v_it_2451_ = v_nextIt_2483_;
v_startInclusive_2452_ = v_startInclusive_2484_;
v_endExclusive_2453_ = v_endExclusive_2485_;
goto v___jp_2450_;
}
}
}
else
{
lean_object* v___x_2487_; 
lean_del_object(v___x_2461_);
lean_dec(v_searcher_2459_);
v___x_2487_ = lean_box(1);
lean_inc(v___x_2447_);
v_it_2451_ = v___x_2487_;
v_startInclusive_2452_ = v_currPos_2458_;
v_endExclusive_2453_ = v___x_2447_;
goto v___jp_2450_;
}
}
}
else
{
lean_dec(v___x_2447_);
lean_dec_ref(v___x_2445_);
return v_b_2449_;
}
v___jp_2450_:
{
lean_object* v___x_2454_; lean_object* v___x_2455_; lean_object* v___x_2456_; lean_object* v___x_2457_; 
lean_inc_ref(v___x_2445_);
v___x_2454_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2454_, 0, v___x_2445_);
lean_ctor_set(v___x_2454_, 1, v_startInclusive_2452_);
lean_ctor_set(v___x_2454_, 2, v_endExclusive_2453_);
v___x_2455_ = l_String_Slice_toString(v___x_2454_);
lean_dec_ref_known(v___x_2454_, 3);
v___x_2456_ = lean_array_push(v_b_2449_, v___x_2455_);
v___x_2457_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_2445_, v___x_2446_, v___x_2447_, v_it_2451_, v___x_2456_);
return v___x_2457_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg___boxed(lean_object* v___x_2489_, lean_object* v___x_2490_, lean_object* v___x_2491_, lean_object* v_a_2492_, lean_object* v_b_2493_){
_start:
{
lean_object* v_res_2494_; 
v_res_2494_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_2489_, v___x_2490_, v___x_2491_, v_a_2492_, v_b_2493_);
lean_dec_ref(v___x_2490_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(lean_object* v_t_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v___x_2498_; lean_object* v_infoState_2499_; uint8_t v_enabled_2500_; 
v___x_2498_ = lean_st_ref_get(v___y_2496_);
v_infoState_2499_ = lean_ctor_get(v___x_2498_, 8);
lean_inc_ref(v_infoState_2499_);
lean_dec(v___x_2498_);
v_enabled_2500_ = lean_ctor_get_uint8(v_infoState_2499_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2499_);
if (v_enabled_2500_ == 0)
{
lean_object* v___x_2501_; lean_object* v___x_2502_; 
lean_dec_ref(v_t_2495_);
v___x_2501_ = lean_box(0);
v___x_2502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2502_, 0, v___x_2501_);
return v___x_2502_;
}
else
{
lean_object* v___x_2503_; lean_object* v_infoState_2504_; lean_object* v_env_2505_; lean_object* v_messages_2506_; lean_object* v_scopes_2507_; lean_object* v_usedQuotCtxts_2508_; lean_object* v_nextMacroScope_2509_; lean_object* v_maxRecDepth_2510_; lean_object* v_ngen_2511_; lean_object* v_auxDeclNGen_2512_; lean_object* v_traceState_2513_; lean_object* v_snapshotTasks_2514_; lean_object* v_prevLinterStates_2515_; lean_object* v_codeQualityEntryTasks_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2538_; 
v___x_2503_ = lean_st_ref_take(v___y_2496_);
v_infoState_2504_ = lean_ctor_get(v___x_2503_, 8);
v_env_2505_ = lean_ctor_get(v___x_2503_, 0);
v_messages_2506_ = lean_ctor_get(v___x_2503_, 1);
v_scopes_2507_ = lean_ctor_get(v___x_2503_, 2);
v_usedQuotCtxts_2508_ = lean_ctor_get(v___x_2503_, 3);
v_nextMacroScope_2509_ = lean_ctor_get(v___x_2503_, 4);
v_maxRecDepth_2510_ = lean_ctor_get(v___x_2503_, 5);
v_ngen_2511_ = lean_ctor_get(v___x_2503_, 6);
v_auxDeclNGen_2512_ = lean_ctor_get(v___x_2503_, 7);
v_traceState_2513_ = lean_ctor_get(v___x_2503_, 9);
v_snapshotTasks_2514_ = lean_ctor_get(v___x_2503_, 10);
v_prevLinterStates_2515_ = lean_ctor_get(v___x_2503_, 11);
v_codeQualityEntryTasks_2516_ = lean_ctor_get(v___x_2503_, 12);
v_isSharedCheck_2538_ = !lean_is_exclusive(v___x_2503_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2518_ = v___x_2503_;
v_isShared_2519_ = v_isSharedCheck_2538_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_codeQualityEntryTasks_2516_);
lean_inc(v_prevLinterStates_2515_);
lean_inc(v_snapshotTasks_2514_);
lean_inc(v_traceState_2513_);
lean_inc(v_infoState_2504_);
lean_inc(v_auxDeclNGen_2512_);
lean_inc(v_ngen_2511_);
lean_inc(v_maxRecDepth_2510_);
lean_inc(v_nextMacroScope_2509_);
lean_inc(v_usedQuotCtxts_2508_);
lean_inc(v_scopes_2507_);
lean_inc(v_messages_2506_);
lean_inc(v_env_2505_);
lean_dec(v___x_2503_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2538_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
uint8_t v_enabled_2520_; lean_object* v_assignment_2521_; lean_object* v_lazyAssignment_2522_; lean_object* v_trees_2523_; lean_object* v___x_2525_; uint8_t v_isShared_2526_; uint8_t v_isSharedCheck_2537_; 
v_enabled_2520_ = lean_ctor_get_uint8(v_infoState_2504_, sizeof(void*)*3);
v_assignment_2521_ = lean_ctor_get(v_infoState_2504_, 0);
v_lazyAssignment_2522_ = lean_ctor_get(v_infoState_2504_, 1);
v_trees_2523_ = lean_ctor_get(v_infoState_2504_, 2);
v_isSharedCheck_2537_ = !lean_is_exclusive(v_infoState_2504_);
if (v_isSharedCheck_2537_ == 0)
{
v___x_2525_ = v_infoState_2504_;
v_isShared_2526_ = v_isSharedCheck_2537_;
goto v_resetjp_2524_;
}
else
{
lean_inc(v_trees_2523_);
lean_inc(v_lazyAssignment_2522_);
lean_inc(v_assignment_2521_);
lean_dec(v_infoState_2504_);
v___x_2525_ = lean_box(0);
v_isShared_2526_ = v_isSharedCheck_2537_;
goto v_resetjp_2524_;
}
v_resetjp_2524_:
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2530_; 
v___x_2527_ = lean_box(0);
v___x_2528_ = l_Lean_PersistentArray_push___redArg(v_trees_2523_, v_t_2495_);
if (v_isShared_2526_ == 0)
{
lean_ctor_set(v___x_2525_, 2, v___x_2528_);
v___x_2530_ = v___x_2525_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_assignment_2521_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v_lazyAssignment_2522_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v___x_2528_);
lean_ctor_set_uint8(v_reuseFailAlloc_2536_, sizeof(void*)*3, v_enabled_2520_);
v___x_2530_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
lean_object* v___x_2532_; 
if (v_isShared_2519_ == 0)
{
lean_ctor_set(v___x_2518_, 8, v___x_2530_);
v___x_2532_ = v___x_2518_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v_env_2505_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_messages_2506_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_scopes_2507_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_usedQuotCtxts_2508_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_nextMacroScope_2509_);
lean_ctor_set(v_reuseFailAlloc_2535_, 5, v_maxRecDepth_2510_);
lean_ctor_set(v_reuseFailAlloc_2535_, 6, v_ngen_2511_);
lean_ctor_set(v_reuseFailAlloc_2535_, 7, v_auxDeclNGen_2512_);
lean_ctor_set(v_reuseFailAlloc_2535_, 8, v___x_2530_);
lean_ctor_set(v_reuseFailAlloc_2535_, 9, v_traceState_2513_);
lean_ctor_set(v_reuseFailAlloc_2535_, 10, v_snapshotTasks_2514_);
lean_ctor_set(v_reuseFailAlloc_2535_, 11, v_prevLinterStates_2515_);
lean_ctor_set(v_reuseFailAlloc_2535_, 12, v_codeQualityEntryTasks_2516_);
v___x_2532_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2533_; lean_object* v___x_2534_; 
v___x_2533_ = lean_st_ref_put(v___y_2496_, v___x_2532_);
v___x_2534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2534_, 0, v___x_2527_);
return v___x_2534_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg___boxed(lean_object* v_t_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_){
_start:
{
lean_object* v_res_2542_; 
v_res_2542_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_2539_, v___y_2540_);
lean_dec(v___y_2540_);
return v_res_2542_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; 
v___x_2543_ = lean_unsigned_to_nat(32u);
v___x_2544_ = lean_mk_empty_array_with_capacity(v___x_2543_);
v___x_2545_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2545_, 0, v___x_2544_);
return v___x_2545_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1(void){
_start:
{
size_t v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; 
v___x_2546_ = ((size_t)5ULL);
v___x_2547_ = lean_unsigned_to_nat(0u);
v___x_2548_ = lean_unsigned_to_nat(32u);
v___x_2549_ = lean_mk_empty_array_with_capacity(v___x_2548_);
v___x_2550_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__0);
v___x_2551_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2551_, 0, v___x_2550_);
lean_ctor_set(v___x_2551_, 1, v___x_2549_);
lean_ctor_set(v___x_2551_, 2, v___x_2547_);
lean_ctor_set(v___x_2551_, 3, v___x_2547_);
lean_ctor_set_usize(v___x_2551_, 4, v___x_2546_);
return v___x_2551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(lean_object* v_t_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
lean_object* v___x_2556_; lean_object* v_infoState_2557_; uint8_t v_enabled_2558_; 
v___x_2556_ = lean_st_ref_get(v___y_2554_);
v_infoState_2557_ = lean_ctor_get(v___x_2556_, 8);
lean_inc_ref(v_infoState_2557_);
lean_dec(v___x_2556_);
v_enabled_2558_ = lean_ctor_get_uint8(v_infoState_2557_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2557_);
if (v_enabled_2558_ == 0)
{
lean_object* v___x_2559_; lean_object* v___x_2560_; 
lean_dec_ref(v_t_2552_);
v___x_2559_ = lean_box(0);
v___x_2560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2560_, 0, v___x_2559_);
return v___x_2560_;
}
else
{
lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; 
v___x_2561_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___closed__1);
v___x_2562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2562_, 0, v_t_2552_);
lean_ctor_set(v___x_2562_, 1, v___x_2561_);
v___x_2563_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v___x_2562_, v___y_2554_);
return v___x_2563_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3___boxed(lean_object* v_t_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v_res_2568_; 
v_res_2568_ = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v_t_2564_, v___y_2565_, v___y_2566_);
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(lean_object* v___x_2569_, lean_object* v_edited_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_){
_start:
{
lean_object* v_fst_2573_; lean_object* v_snd_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2598_; 
v_fst_2573_ = lean_ctor_get(v_a_2572_, 0);
v_snd_2574_ = lean_ctor_get(v_a_2572_, 1);
v_isSharedCheck_2598_ = !lean_is_exclusive(v_a_2572_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2576_ = v_a_2572_;
v_isShared_2577_ = v_isSharedCheck_2598_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_snd_2574_);
lean_inc(v_fst_2573_);
lean_dec(v_a_2572_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2598_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
uint8_t v___x_2578_; 
v___x_2578_ = lean_nat_dec_lt(v_snd_2574_, v___x_2569_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2580_; 
if (v_isShared_2577_ == 0)
{
v___x_2580_ = v___x_2576_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_fst_2573_);
lean_ctor_set(v_reuseFailAlloc_2581_, 1, v_snd_2574_);
v___x_2580_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
return v___x_2580_;
}
}
else
{
lean_object* v___x_2582_; lean_object* v___x_2583_; uint8_t v___x_2584_; 
v___x_2582_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2583_ = lean_array_get_borrowed(v___x_2582_, v_edited_2570_, v_snd_2574_);
v___x_2584_ = lean_string_dec_eq(v___x_2583_, v_a_2571_);
if (v___x_2584_ == 0)
{
uint8_t v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2588_; 
v___x_2585_ = 0;
v___x_2586_ = lean_box(v___x_2585_);
lean_inc(v___x_2583_);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 1, v___x_2583_);
lean_ctor_set(v___x_2576_, 0, v___x_2586_);
v___x_2588_ = v___x_2576_;
goto v_reusejp_2587_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v___x_2586_);
lean_ctor_set(v_reuseFailAlloc_2594_, 1, v___x_2583_);
v___x_2588_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2587_;
}
v_reusejp_2587_:
{
lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; 
v___x_2589_ = lean_array_push(v_fst_2573_, v___x_2588_);
v___x_2590_ = lean_unsigned_to_nat(1u);
v___x_2591_ = lean_nat_add(v_snd_2574_, v___x_2590_);
lean_dec(v_snd_2574_);
v___x_2592_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2592_, 0, v___x_2589_);
lean_ctor_set(v___x_2592_, 1, v___x_2591_);
v_a_2572_ = v___x_2592_;
goto _start;
}
}
else
{
lean_object* v___x_2596_; 
if (v_isShared_2577_ == 0)
{
v___x_2596_ = v___x_2576_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v_fst_2573_);
lean_ctor_set(v_reuseFailAlloc_2597_, 1, v_snd_2574_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg___boxed(lean_object* v___x_2599_, lean_object* v_edited_2600_, lean_object* v_a_2601_, lean_object* v_a_2602_){
_start:
{
lean_object* v_res_2603_; 
v_res_2603_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2599_, v_edited_2600_, v_a_2601_, v_a_2602_);
lean_dec_ref(v_a_2601_);
lean_dec_ref(v_edited_2600_);
lean_dec(v___x_2599_);
return v_res_2603_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(lean_object* v___x_2604_, lean_object* v_original_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_fst_2608_; lean_object* v_snd_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2633_; 
v_fst_2608_ = lean_ctor_get(v_a_2607_, 0);
v_snd_2609_ = lean_ctor_get(v_a_2607_, 1);
v_isSharedCheck_2633_ = !lean_is_exclusive(v_a_2607_);
if (v_isSharedCheck_2633_ == 0)
{
v___x_2611_ = v_a_2607_;
v_isShared_2612_ = v_isSharedCheck_2633_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_snd_2609_);
lean_inc(v_fst_2608_);
lean_dec(v_a_2607_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2633_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
uint8_t v___x_2613_; 
v___x_2613_ = lean_nat_dec_lt(v_snd_2609_, v___x_2604_);
if (v___x_2613_ == 0)
{
lean_object* v___x_2615_; 
if (v_isShared_2612_ == 0)
{
v___x_2615_ = v___x_2611_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2616_; 
v_reuseFailAlloc_2616_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2616_, 0, v_fst_2608_);
lean_ctor_set(v_reuseFailAlloc_2616_, 1, v_snd_2609_);
v___x_2615_ = v_reuseFailAlloc_2616_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
return v___x_2615_;
}
}
else
{
lean_object* v___x_2617_; lean_object* v___x_2618_; uint8_t v___x_2619_; 
v___x_2617_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___x_2618_ = lean_array_get_borrowed(v___x_2617_, v_original_2605_, v_snd_2609_);
v___x_2619_ = lean_string_dec_eq(v___x_2618_, v_a_2606_);
if (v___x_2619_ == 0)
{
uint8_t v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2623_; 
v___x_2620_ = 1;
v___x_2621_ = lean_box(v___x_2620_);
lean_inc(v___x_2618_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 1, v___x_2618_);
lean_ctor_set(v___x_2611_, 0, v___x_2621_);
v___x_2623_ = v___x_2611_;
goto v_reusejp_2622_;
}
else
{
lean_object* v_reuseFailAlloc_2629_; 
v_reuseFailAlloc_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2629_, 0, v___x_2621_);
lean_ctor_set(v_reuseFailAlloc_2629_, 1, v___x_2618_);
v___x_2623_ = v_reuseFailAlloc_2629_;
goto v_reusejp_2622_;
}
v_reusejp_2622_:
{
lean_object* v___x_2624_; lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2624_ = lean_array_push(v_fst_2608_, v___x_2623_);
v___x_2625_ = lean_unsigned_to_nat(1u);
v___x_2626_ = lean_nat_add(v_snd_2609_, v___x_2625_);
lean_dec(v_snd_2609_);
v___x_2627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2627_, 0, v___x_2624_);
lean_ctor_set(v___x_2627_, 1, v___x_2626_);
v_a_2607_ = v___x_2627_;
goto _start;
}
}
else
{
lean_object* v___x_2631_; 
if (v_isShared_2612_ == 0)
{
v___x_2631_ = v___x_2611_;
goto v_reusejp_2630_;
}
else
{
lean_object* v_reuseFailAlloc_2632_; 
v_reuseFailAlloc_2632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2632_, 0, v_fst_2608_);
lean_ctor_set(v_reuseFailAlloc_2632_, 1, v_snd_2609_);
v___x_2631_ = v_reuseFailAlloc_2632_;
goto v_reusejp_2630_;
}
v_reusejp_2630_:
{
return v___x_2631_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg___boxed(lean_object* v___x_2634_, lean_object* v_original_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_){
_start:
{
lean_object* v_res_2638_; 
v_res_2638_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2634_, v_original_2635_, v_a_2636_, v_a_2637_);
lean_dec_ref(v_a_2636_);
lean_dec_ref(v_original_2635_);
lean_dec(v___x_2634_);
return v_res_2638_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(lean_object* v___x_2639_, lean_object* v_original_2640_, lean_object* v___x_2641_, lean_object* v_edited_2642_, lean_object* v_as_2643_, size_t v_sz_2644_, size_t v_i_2645_, lean_object* v_b_2646_){
_start:
{
uint8_t v___x_2647_; 
v___x_2647_ = lean_usize_dec_lt(v_i_2645_, v_sz_2644_);
if (v___x_2647_ == 0)
{
return v_b_2646_;
}
else
{
lean_object* v_snd_2648_; lean_object* v_fst_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2696_; 
v_snd_2648_ = lean_ctor_get(v_b_2646_, 1);
v_fst_2649_ = lean_ctor_get(v_b_2646_, 0);
v_isSharedCheck_2696_ = !lean_is_exclusive(v_b_2646_);
if (v_isSharedCheck_2696_ == 0)
{
v___x_2651_ = v_b_2646_;
v_isShared_2652_ = v_isSharedCheck_2696_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_snd_2648_);
lean_inc(v_fst_2649_);
lean_dec(v_b_2646_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2696_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v_fst_2653_; lean_object* v_snd_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2695_; 
v_fst_2653_ = lean_ctor_get(v_snd_2648_, 0);
v_snd_2654_ = lean_ctor_get(v_snd_2648_, 1);
v_isSharedCheck_2695_ = !lean_is_exclusive(v_snd_2648_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2656_ = v_snd_2648_;
v_isShared_2657_ = v_isSharedCheck_2695_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_snd_2654_);
lean_inc(v_fst_2653_);
lean_dec(v_snd_2648_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2695_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v_a_2658_; lean_object* v___x_2660_; 
v_a_2658_ = lean_array_uget_borrowed(v_as_2643_, v_i_2645_);
if (v_isShared_2657_ == 0)
{
lean_ctor_set(v___x_2656_, 1, v_fst_2653_);
lean_ctor_set(v___x_2656_, 0, v_fst_2649_);
v___x_2660_ = v___x_2656_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2694_; 
v_reuseFailAlloc_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2694_, 0, v_fst_2649_);
lean_ctor_set(v_reuseFailAlloc_2694_, 1, v_fst_2653_);
v___x_2660_ = v_reuseFailAlloc_2694_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2661_; lean_object* v_fst_2662_; lean_object* v_snd_2663_; lean_object* v___x_2665_; uint8_t v_isShared_2666_; uint8_t v_isSharedCheck_2693_; 
v___x_2661_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2639_, v_original_2640_, v_a_2658_, v___x_2660_);
v_fst_2662_ = lean_ctor_get(v___x_2661_, 0);
v_snd_2663_ = lean_ctor_get(v___x_2661_, 1);
v_isSharedCheck_2693_ = !lean_is_exclusive(v___x_2661_);
if (v_isSharedCheck_2693_ == 0)
{
v___x_2665_ = v___x_2661_;
v_isShared_2666_ = v_isSharedCheck_2693_;
goto v_resetjp_2664_;
}
else
{
lean_inc(v_snd_2663_);
lean_inc(v_fst_2662_);
lean_dec(v___x_2661_);
v___x_2665_ = lean_box(0);
v_isShared_2666_ = v_isSharedCheck_2693_;
goto v_resetjp_2664_;
}
v_resetjp_2664_:
{
lean_object* v___x_2668_; 
if (v_isShared_2666_ == 0)
{
lean_ctor_set(v___x_2665_, 1, v_snd_2654_);
v___x_2668_ = v___x_2665_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v_fst_2662_);
lean_ctor_set(v_reuseFailAlloc_2692_, 1, v_snd_2654_);
v___x_2668_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
lean_object* v___x_2669_; lean_object* v_fst_2670_; lean_object* v_snd_2671_; lean_object* v___x_2673_; uint8_t v_isShared_2674_; uint8_t v_isSharedCheck_2691_; 
v___x_2669_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2641_, v_edited_2642_, v_a_2658_, v___x_2668_);
v_fst_2670_ = lean_ctor_get(v___x_2669_, 0);
v_snd_2671_ = lean_ctor_get(v___x_2669_, 1);
v_isSharedCheck_2691_ = !lean_is_exclusive(v___x_2669_);
if (v_isSharedCheck_2691_ == 0)
{
v___x_2673_ = v___x_2669_;
v_isShared_2674_ = v_isSharedCheck_2691_;
goto v_resetjp_2672_;
}
else
{
lean_inc(v_snd_2671_);
lean_inc(v_fst_2670_);
lean_dec(v___x_2669_);
v___x_2673_ = lean_box(0);
v_isShared_2674_ = v_isSharedCheck_2691_;
goto v_resetjp_2672_;
}
v_resetjp_2672_:
{
uint8_t v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2678_; 
v___x_2675_ = 2;
v___x_2676_ = lean_box(v___x_2675_);
lean_inc(v_a_2658_);
if (v_isShared_2674_ == 0)
{
lean_ctor_set(v___x_2673_, 1, v_a_2658_);
lean_ctor_set(v___x_2673_, 0, v___x_2676_);
v___x_2678_ = v___x_2673_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2690_; 
v_reuseFailAlloc_2690_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2690_, 0, v___x_2676_);
lean_ctor_set(v_reuseFailAlloc_2690_, 1, v_a_2658_);
v___x_2678_ = v_reuseFailAlloc_2690_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2684_; 
v___x_2679_ = lean_array_push(v_fst_2670_, v___x_2678_);
v___x_2680_ = lean_unsigned_to_nat(1u);
v___x_2681_ = lean_nat_add(v_snd_2663_, v___x_2680_);
lean_dec(v_snd_2663_);
v___x_2682_ = lean_nat_add(v_snd_2671_, v___x_2680_);
lean_dec(v_snd_2671_);
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 1, v___x_2682_);
lean_ctor_set(v___x_2651_, 0, v___x_2681_);
v___x_2684_ = v___x_2651_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2689_; 
v_reuseFailAlloc_2689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2689_, 0, v___x_2681_);
lean_ctor_set(v_reuseFailAlloc_2689_, 1, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2689_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
lean_object* v___x_2685_; size_t v___x_2686_; size_t v___x_2687_; 
v___x_2685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2679_);
lean_ctor_set(v___x_2685_, 1, v___x_2684_);
v___x_2686_ = ((size_t)1ULL);
v___x_2687_ = lean_usize_add(v_i_2645_, v___x_2686_);
v_i_2645_ = v___x_2687_;
v_b_2646_ = v___x_2685_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24___boxed(lean_object* v___x_2697_, lean_object* v_original_2698_, lean_object* v___x_2699_, lean_object* v_edited_2700_, lean_object* v_as_2701_, lean_object* v_sz_2702_, lean_object* v_i_2703_, lean_object* v_b_2704_){
_start:
{
size_t v_sz_boxed_2705_; size_t v_i_boxed_2706_; lean_object* v_res_2707_; 
v_sz_boxed_2705_ = lean_unbox_usize(v_sz_2702_);
lean_dec(v_sz_2702_);
v_i_boxed_2706_ = lean_unbox_usize(v_i_2703_);
lean_dec(v_i_2703_);
v_res_2707_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2697_, v_original_2698_, v___x_2699_, v_edited_2700_, v_as_2701_, v_sz_boxed_2705_, v_i_boxed_2706_, v_b_2704_);
lean_dec_ref(v_as_2701_);
lean_dec_ref(v_edited_2700_);
lean_dec(v___x_2699_);
lean_dec_ref(v_original_2698_);
lean_dec(v___x_2697_);
return v_res_2707_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(lean_object* v___x_2708_, lean_object* v_edited_2709_, lean_object* v___x_2710_, lean_object* v_original_2711_, lean_object* v_as_2712_, size_t v_sz_2713_, size_t v_i_2714_, lean_object* v_b_2715_){
_start:
{
uint8_t v___x_2716_; 
v___x_2716_ = lean_usize_dec_lt(v_i_2714_, v_sz_2713_);
if (v___x_2716_ == 0)
{
return v_b_2715_;
}
else
{
lean_object* v_snd_2717_; lean_object* v_fst_2718_; lean_object* v___x_2720_; uint8_t v_isShared_2721_; uint8_t v_isSharedCheck_2765_; 
v_snd_2717_ = lean_ctor_get(v_b_2715_, 1);
v_fst_2718_ = lean_ctor_get(v_b_2715_, 0);
v_isSharedCheck_2765_ = !lean_is_exclusive(v_b_2715_);
if (v_isSharedCheck_2765_ == 0)
{
v___x_2720_ = v_b_2715_;
v_isShared_2721_ = v_isSharedCheck_2765_;
goto v_resetjp_2719_;
}
else
{
lean_inc(v_snd_2717_);
lean_inc(v_fst_2718_);
lean_dec(v_b_2715_);
v___x_2720_ = lean_box(0);
v_isShared_2721_ = v_isSharedCheck_2765_;
goto v_resetjp_2719_;
}
v_resetjp_2719_:
{
lean_object* v_fst_2722_; lean_object* v_snd_2723_; lean_object* v___x_2725_; uint8_t v_isShared_2726_; uint8_t v_isSharedCheck_2764_; 
v_fst_2722_ = lean_ctor_get(v_snd_2717_, 0);
v_snd_2723_ = lean_ctor_get(v_snd_2717_, 1);
v_isSharedCheck_2764_ = !lean_is_exclusive(v_snd_2717_);
if (v_isSharedCheck_2764_ == 0)
{
v___x_2725_ = v_snd_2717_;
v_isShared_2726_ = v_isSharedCheck_2764_;
goto v_resetjp_2724_;
}
else
{
lean_inc(v_snd_2723_);
lean_inc(v_fst_2722_);
lean_dec(v_snd_2717_);
v___x_2725_ = lean_box(0);
v_isShared_2726_ = v_isSharedCheck_2764_;
goto v_resetjp_2724_;
}
v_resetjp_2724_:
{
lean_object* v_a_2727_; lean_object* v___x_2729_; 
v_a_2727_ = lean_array_uget_borrowed(v_as_2712_, v_i_2714_);
if (v_isShared_2726_ == 0)
{
lean_ctor_set(v___x_2725_, 1, v_fst_2722_);
lean_ctor_set(v___x_2725_, 0, v_fst_2718_);
v___x_2729_ = v___x_2725_;
goto v_reusejp_2728_;
}
else
{
lean_object* v_reuseFailAlloc_2763_; 
v_reuseFailAlloc_2763_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2763_, 0, v_fst_2718_);
lean_ctor_set(v_reuseFailAlloc_2763_, 1, v_fst_2722_);
v___x_2729_ = v_reuseFailAlloc_2763_;
goto v_reusejp_2728_;
}
v_reusejp_2728_:
{
lean_object* v___x_2730_; lean_object* v_fst_2731_; lean_object* v_snd_2732_; lean_object* v___x_2734_; uint8_t v_isShared_2735_; uint8_t v_isSharedCheck_2762_; 
v___x_2730_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_2710_, v_original_2711_, v_a_2727_, v___x_2729_);
v_fst_2731_ = lean_ctor_get(v___x_2730_, 0);
v_snd_2732_ = lean_ctor_get(v___x_2730_, 1);
v_isSharedCheck_2762_ = !lean_is_exclusive(v___x_2730_);
if (v_isSharedCheck_2762_ == 0)
{
v___x_2734_ = v___x_2730_;
v_isShared_2735_ = v_isSharedCheck_2762_;
goto v_resetjp_2733_;
}
else
{
lean_inc(v_snd_2732_);
lean_inc(v_fst_2731_);
lean_dec(v___x_2730_);
v___x_2734_ = lean_box(0);
v_isShared_2735_ = v_isSharedCheck_2762_;
goto v_resetjp_2733_;
}
v_resetjp_2733_:
{
lean_object* v___x_2737_; 
if (v_isShared_2735_ == 0)
{
lean_ctor_set(v___x_2734_, 1, v_snd_2723_);
v___x_2737_ = v___x_2734_;
goto v_reusejp_2736_;
}
else
{
lean_object* v_reuseFailAlloc_2761_; 
v_reuseFailAlloc_2761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2761_, 0, v_fst_2731_);
lean_ctor_set(v_reuseFailAlloc_2761_, 1, v_snd_2723_);
v___x_2737_ = v_reuseFailAlloc_2761_;
goto v_reusejp_2736_;
}
v_reusejp_2736_:
{
lean_object* v___x_2738_; lean_object* v_fst_2739_; lean_object* v_snd_2740_; lean_object* v___x_2742_; uint8_t v_isShared_2743_; uint8_t v_isSharedCheck_2760_; 
v___x_2738_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_2708_, v_edited_2709_, v_a_2727_, v___x_2737_);
v_fst_2739_ = lean_ctor_get(v___x_2738_, 0);
v_snd_2740_ = lean_ctor_get(v___x_2738_, 1);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2738_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2742_ = v___x_2738_;
v_isShared_2743_ = v_isSharedCheck_2760_;
goto v_resetjp_2741_;
}
else
{
lean_inc(v_snd_2740_);
lean_inc(v_fst_2739_);
lean_dec(v___x_2738_);
v___x_2742_ = lean_box(0);
v_isShared_2743_ = v_isSharedCheck_2760_;
goto v_resetjp_2741_;
}
v_resetjp_2741_:
{
uint8_t v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2747_; 
v___x_2744_ = 2;
v___x_2745_ = lean_box(v___x_2744_);
lean_inc(v_a_2727_);
if (v_isShared_2743_ == 0)
{
lean_ctor_set(v___x_2742_, 1, v_a_2727_);
lean_ctor_set(v___x_2742_, 0, v___x_2745_);
v___x_2747_ = v___x_2742_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v___x_2745_);
lean_ctor_set(v_reuseFailAlloc_2759_, 1, v_a_2727_);
v___x_2747_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2753_; 
v___x_2748_ = lean_array_push(v_fst_2739_, v___x_2747_);
v___x_2749_ = lean_unsigned_to_nat(1u);
v___x_2750_ = lean_nat_add(v_snd_2732_, v___x_2749_);
lean_dec(v_snd_2732_);
v___x_2751_ = lean_nat_add(v_snd_2740_, v___x_2749_);
lean_dec(v_snd_2740_);
if (v_isShared_2721_ == 0)
{
lean_ctor_set(v___x_2720_, 1, v___x_2751_);
lean_ctor_set(v___x_2720_, 0, v___x_2750_);
v___x_2753_ = v___x_2720_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2758_; 
v_reuseFailAlloc_2758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2758_, 0, v___x_2750_);
lean_ctor_set(v_reuseFailAlloc_2758_, 1, v___x_2751_);
v___x_2753_ = v_reuseFailAlloc_2758_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
lean_object* v___x_2754_; size_t v___x_2755_; size_t v___x_2756_; lean_object* v___x_2757_; 
v___x_2754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2754_, 0, v___x_2748_);
lean_ctor_set(v___x_2754_, 1, v___x_2753_);
v___x_2755_ = ((size_t)1ULL);
v___x_2756_ = lean_usize_add(v_i_2714_, v___x_2755_);
v___x_2757_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13_spec__24(v___x_2710_, v_original_2711_, v___x_2708_, v_edited_2709_, v_as_2712_, v_sz_2713_, v___x_2756_, v___x_2754_);
return v___x_2757_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13___boxed(lean_object* v___x_2766_, lean_object* v_edited_2767_, lean_object* v___x_2768_, lean_object* v_original_2769_, lean_object* v_as_2770_, lean_object* v_sz_2771_, lean_object* v_i_2772_, lean_object* v_b_2773_){
_start:
{
size_t v_sz_boxed_2774_; size_t v_i_boxed_2775_; lean_object* v_res_2776_; 
v_sz_boxed_2774_ = lean_unbox_usize(v_sz_2771_);
lean_dec(v_sz_2771_);
v_i_boxed_2775_ = lean_unbox_usize(v_i_2772_);
lean_dec(v_i_2772_);
v_res_2776_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_2766_, v_edited_2767_, v___x_2768_, v_original_2769_, v_as_2770_, v_sz_boxed_2774_, v_i_boxed_2775_, v_b_2773_);
lean_dec_ref(v_as_2770_);
lean_dec_ref(v_original_2769_);
lean_dec(v___x_2768_);
lean_dec_ref(v_edited_2767_);
lean_dec(v___x_2766_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(lean_object* v___x_2777_, lean_object* v_original_2778_, lean_object* v_a_2779_){
_start:
{
lean_object* v_fst_2780_; lean_object* v_snd_2781_; lean_object* v___x_2783_; uint8_t v_isShared_2784_; uint8_t v_isSharedCheck_2800_; 
v_fst_2780_ = lean_ctor_get(v_a_2779_, 0);
v_snd_2781_ = lean_ctor_get(v_a_2779_, 1);
v_isSharedCheck_2800_ = !lean_is_exclusive(v_a_2779_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2783_ = v_a_2779_;
v_isShared_2784_ = v_isSharedCheck_2800_;
goto v_resetjp_2782_;
}
else
{
lean_inc(v_snd_2781_);
lean_inc(v_fst_2780_);
lean_dec(v_a_2779_);
v___x_2783_ = lean_box(0);
v_isShared_2784_ = v_isSharedCheck_2800_;
goto v_resetjp_2782_;
}
v_resetjp_2782_:
{
uint8_t v___x_2785_; 
v___x_2785_ = lean_nat_dec_lt(v_snd_2781_, v___x_2777_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2787_; 
if (v_isShared_2784_ == 0)
{
v___x_2787_ = v___x_2783_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v_fst_2780_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_snd_2781_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
return v___x_2787_;
}
}
else
{
uint8_t v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2793_; 
v___x_2789_ = 1;
v___x_2790_ = lean_array_fget_borrowed(v_original_2778_, v_snd_2781_);
v___x_2791_ = lean_box(v___x_2789_);
lean_inc(v___x_2790_);
if (v_isShared_2784_ == 0)
{
lean_ctor_set(v___x_2783_, 1, v___x_2790_);
lean_ctor_set(v___x_2783_, 0, v___x_2791_);
v___x_2793_ = v___x_2783_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v___x_2791_);
lean_ctor_set(v_reuseFailAlloc_2799_, 1, v___x_2790_);
v___x_2793_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2794_ = lean_array_push(v_fst_2780_, v___x_2793_);
v___x_2795_ = lean_unsigned_to_nat(1u);
v___x_2796_ = lean_nat_add(v_snd_2781_, v___x_2795_);
lean_dec(v_snd_2781_);
v___x_2797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2797_, 0, v___x_2794_);
lean_ctor_set(v___x_2797_, 1, v___x_2796_);
v_a_2779_ = v___x_2797_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg___boxed(lean_object* v___x_2801_, lean_object* v_original_2802_, lean_object* v_a_2803_){
_start:
{
lean_object* v_res_2804_; 
v_res_2804_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_2801_, v_original_2802_, v_a_2803_);
lean_dec_ref(v_original_2802_);
lean_dec(v___x_2801_);
return v_res_2804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(size_t v_sz_2805_, size_t v_i_2806_, lean_object* v_bs_2807_){
_start:
{
uint8_t v___x_2808_; 
v___x_2808_ = lean_usize_dec_lt(v_i_2806_, v_sz_2805_);
if (v___x_2808_ == 0)
{
return v_bs_2807_;
}
else
{
lean_object* v_v_2809_; lean_object* v___x_2810_; lean_object* v_bs_x27_2811_; uint8_t v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; size_t v___x_2815_; size_t v___x_2816_; lean_object* v___x_2817_; 
v_v_2809_ = lean_array_uget(v_bs_2807_, v_i_2806_);
v___x_2810_ = lean_unsigned_to_nat(0u);
v_bs_x27_2811_ = lean_array_uset(v_bs_2807_, v_i_2806_, v___x_2810_);
v___x_2812_ = 0;
v___x_2813_ = lean_box(v___x_2812_);
v___x_2814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2814_, 0, v___x_2813_);
lean_ctor_set(v___x_2814_, 1, v_v_2809_);
v___x_2815_ = ((size_t)1ULL);
v___x_2816_ = lean_usize_add(v_i_2806_, v___x_2815_);
v___x_2817_ = lean_array_uset(v_bs_x27_2811_, v_i_2806_, v___x_2814_);
v_i_2806_ = v___x_2816_;
v_bs_2807_ = v___x_2817_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17___boxed(lean_object* v_sz_2819_, lean_object* v_i_2820_, lean_object* v_bs_2821_){
_start:
{
size_t v_sz_boxed_2822_; size_t v_i_boxed_2823_; lean_object* v_res_2824_; 
v_sz_boxed_2822_ = lean_unbox_usize(v_sz_2819_);
lean_dec(v_sz_2819_);
v_i_boxed_2823_ = lean_unbox_usize(v_i_2820_);
lean_dec(v_i_2820_);
v_res_2824_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_boxed_2822_, v_i_boxed_2823_, v_bs_2821_);
return v_res_2824_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(lean_object* v___x_2825_, lean_object* v_edited_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v_fst_2828_; lean_object* v_snd_2829_; lean_object* v___x_2831_; uint8_t v_isShared_2832_; uint8_t v_isSharedCheck_2848_; 
v_fst_2828_ = lean_ctor_get(v_a_2827_, 0);
v_snd_2829_ = lean_ctor_get(v_a_2827_, 1);
v_isSharedCheck_2848_ = !lean_is_exclusive(v_a_2827_);
if (v_isSharedCheck_2848_ == 0)
{
v___x_2831_ = v_a_2827_;
v_isShared_2832_ = v_isSharedCheck_2848_;
goto v_resetjp_2830_;
}
else
{
lean_inc(v_snd_2829_);
lean_inc(v_fst_2828_);
lean_dec(v_a_2827_);
v___x_2831_ = lean_box(0);
v_isShared_2832_ = v_isSharedCheck_2848_;
goto v_resetjp_2830_;
}
v_resetjp_2830_:
{
uint8_t v___x_2833_; 
v___x_2833_ = lean_nat_dec_lt(v_snd_2829_, v___x_2825_);
if (v___x_2833_ == 0)
{
lean_object* v___x_2835_; 
if (v_isShared_2832_ == 0)
{
v___x_2835_ = v___x_2831_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_fst_2828_);
lean_ctor_set(v_reuseFailAlloc_2836_, 1, v_snd_2829_);
v___x_2835_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
return v___x_2835_;
}
}
else
{
uint8_t v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2841_; 
v___x_2837_ = 0;
v___x_2838_ = lean_array_fget_borrowed(v_edited_2826_, v_snd_2829_);
v___x_2839_ = lean_box(v___x_2837_);
lean_inc(v___x_2838_);
if (v_isShared_2832_ == 0)
{
lean_ctor_set(v___x_2831_, 1, v___x_2838_);
lean_ctor_set(v___x_2831_, 0, v___x_2839_);
v___x_2841_ = v___x_2831_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2847_; 
v_reuseFailAlloc_2847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2847_, 0, v___x_2839_);
lean_ctor_set(v_reuseFailAlloc_2847_, 1, v___x_2838_);
v___x_2841_ = v_reuseFailAlloc_2847_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; 
v___x_2842_ = lean_array_push(v_fst_2828_, v___x_2841_);
v___x_2843_ = lean_unsigned_to_nat(1u);
v___x_2844_ = lean_nat_add(v_snd_2829_, v___x_2843_);
lean_dec(v_snd_2829_);
v___x_2845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2845_, 0, v___x_2842_);
lean_ctor_set(v___x_2845_, 1, v___x_2844_);
v_a_2827_ = v___x_2845_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg___boxed(lean_object* v___x_2849_, lean_object* v_edited_2850_, lean_object* v_a_2851_){
_start:
{
lean_object* v_res_2852_; 
v_res_2852_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_2849_, v_edited_2850_, v_a_2851_);
lean_dec_ref(v_edited_2850_);
lean_dec(v___x_2849_);
return v_res_2852_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(lean_object* v_x_2853_, lean_object* v_x_2854_){
_start:
{
if (!lean_is_scalar(v_x_2854_))
{
lean_object* v_key_2855_; lean_object* v_value_2856_; lean_object* v_tail_2857_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; 
v_key_2855_ = lean_ctor_get(v_x_2854_, 0);
v_value_2856_ = lean_ctor_get(v_x_2854_, 1);
v_tail_2857_ = lean_ctor_get(v_x_2854_, 2);
v___x_2858_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2853_, v_tail_2857_);
lean_inc(v_value_2856_);
lean_inc(v_key_2855_);
v___x_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2859_, 0, v_key_2855_);
lean_ctor_set(v___x_2859_, 1, v_value_2856_);
v___x_2860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2860_, 0, v___x_2859_);
lean_ctor_set(v___x_2860_, 1, v___x_2858_);
return v___x_2860_;
}
else
{
lean_inc(v_x_2853_);
return v_x_2853_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17___boxed(lean_object* v_x_2861_, lean_object* v_x_2862_){
_start:
{
lean_object* v_res_2863_; 
v_res_2863_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_x_2861_, v_x_2862_);
lean_dec(v_x_2862_);
lean_dec(v_x_2861_);
return v_res_2863_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(lean_object* v_as_2864_, size_t v_i_2865_, size_t v_stop_2866_, lean_object* v_b_2867_){
_start:
{
uint8_t v___x_2868_; 
v___x_2868_ = lean_usize_dec_eq(v_i_2865_, v_stop_2866_);
if (v___x_2868_ == 0)
{
size_t v___x_2869_; size_t v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; 
v___x_2869_ = ((size_t)1ULL);
v___x_2870_ = lean_usize_sub(v_i_2865_, v___x_2869_);
v___x_2871_ = lean_array_uget_borrowed(v_as_2864_, v___x_2870_);
v___x_2872_ = l_Std_DHashMap_Internal_AssocList_foldrM___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__17(v_b_2867_, v___x_2871_);
lean_dec(v_b_2867_);
v_i_2865_ = v___x_2870_;
v_b_2867_ = v___x_2872_;
goto _start;
}
else
{
return v_b_2867_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18___boxed(lean_object* v_as_2874_, lean_object* v_i_2875_, lean_object* v_stop_2876_, lean_object* v_b_2877_){
_start:
{
size_t v_i_boxed_2878_; size_t v_stop_boxed_2879_; lean_object* v_res_2880_; 
v_i_boxed_2878_ = lean_unbox_usize(v_i_2875_);
lean_dec(v_i_2875_);
v_stop_boxed_2879_ = lean_unbox_usize(v_stop_2876_);
lean_dec(v_stop_2876_);
v_res_2880_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_as_2874_, v_i_boxed_2878_, v_stop_boxed_2879_, v_b_2877_);
lean_dec_ref(v_as_2874_);
return v_res_2880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(lean_object* v_left_2881_, lean_object* v_right_2882_, lean_object* v_pref_2883_){
_start:
{
lean_object* v_start_2884_; lean_object* v_stop_2885_; lean_object* v_i_2886_; lean_object* v___x_2892_; uint8_t v___x_2893_; 
v_start_2884_ = lean_ctor_get(v_left_2881_, 1);
v_stop_2885_ = lean_ctor_get(v_left_2881_, 2);
v_i_2886_ = lean_array_get_size(v_pref_2883_);
v___x_2892_ = lean_nat_sub(v_stop_2885_, v_start_2884_);
v___x_2893_ = lean_nat_dec_lt(v_i_2886_, v___x_2892_);
lean_dec(v___x_2892_);
if (v___x_2893_ == 0)
{
goto v___jp_2887_;
}
else
{
lean_object* v_start_2894_; lean_object* v_stop_2895_; lean_object* v___x_2896_; uint8_t v___x_2897_; 
v_start_2894_ = lean_ctor_get(v_right_2882_, 1);
v_stop_2895_ = lean_ctor_get(v_right_2882_, 2);
v___x_2896_ = lean_nat_sub(v_stop_2895_, v_start_2894_);
v___x_2897_ = lean_nat_dec_lt(v_i_2886_, v___x_2896_);
lean_dec(v___x_2896_);
if (v___x_2897_ == 0)
{
goto v___jp_2887_;
}
else
{
lean_object* v___x_2898_; lean_object* v___x_2899_; uint8_t v___x_2900_; 
v___x_2898_ = l_Subarray_get___redArg(v_left_2881_, v_i_2886_);
v___x_2899_ = l_Subarray_get___redArg(v_right_2882_, v_i_2886_);
v___x_2900_ = lean_string_dec_eq(v___x_2898_, v___x_2899_);
lean_dec(v___x_2899_);
if (v___x_2900_ == 0)
{
lean_object* v___x_2901_; lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
lean_dec(v___x_2898_);
v___x_2901_ = l_Subarray_drop___redArg(v_left_2881_, v_i_2886_);
v___x_2902_ = l_Subarray_drop___redArg(v_right_2882_, v_i_2886_);
v___x_2903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2903_, 0, v___x_2901_);
lean_ctor_set(v___x_2903_, 1, v___x_2902_);
v___x_2904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2904_, 0, v_pref_2883_);
lean_ctor_set(v___x_2904_, 1, v___x_2903_);
return v___x_2904_;
}
else
{
lean_object* v___x_2905_; 
v___x_2905_ = lean_array_push(v_pref_2883_, v___x_2898_);
v_pref_2883_ = v___x_2905_;
goto _start;
}
}
}
v___jp_2887_:
{
lean_object* v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; 
v___x_2888_ = l_Subarray_drop___redArg(v_left_2881_, v_i_2886_);
v___x_2889_ = l_Subarray_drop___redArg(v_right_2882_, v_i_2886_);
v___x_2890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2890_, 0, v___x_2888_);
lean_ctor_set(v___x_2890_, 1, v___x_2889_);
v___x_2891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2891_, 0, v_pref_2883_);
lean_ctor_set(v___x_2891_, 1, v___x_2890_);
return v___x_2891_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(lean_object* v_left_2909_, lean_object* v_right_2910_){
_start:
{
lean_object* v___x_2911_; lean_object* v___x_2912_; 
v___x_2911_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_2912_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchPrefix_go___at___00Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14_spec__18(v_left_2909_, v_right_2910_, v___x_2911_);
return v___x_2912_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(lean_object* v_a_2913_, lean_object* v_b_2914_, lean_object* v_x_2915_){
_start:
{
if (!lean_is_scalar(v_x_2915_))
{
lean_object* v_key_2916_; lean_object* v_value_2917_; lean_object* v_tail_2918_; lean_object* v___x_2920_; uint8_t v_isShared_2921_; uint8_t v_isSharedCheck_2930_; 
v_key_2916_ = lean_ctor_get(v_x_2915_, 0);
v_value_2917_ = lean_ctor_get(v_x_2915_, 1);
v_tail_2918_ = lean_ctor_get(v_x_2915_, 2);
v_isSharedCheck_2930_ = !lean_is_exclusive(v_x_2915_);
if (v_isSharedCheck_2930_ == 0)
{
v___x_2920_ = v_x_2915_;
v_isShared_2921_ = v_isSharedCheck_2930_;
goto v_resetjp_2919_;
}
else
{
lean_inc(v_tail_2918_);
lean_inc(v_value_2917_);
lean_inc(v_key_2916_);
lean_dec(v_x_2915_);
v___x_2920_ = lean_box(0);
v_isShared_2921_ = v_isSharedCheck_2930_;
goto v_resetjp_2919_;
}
v_resetjp_2919_:
{
uint8_t v___x_2922_; 
v___x_2922_ = lean_string_dec_eq(v_key_2916_, v_a_2913_);
if (v___x_2922_ == 0)
{
lean_object* v___x_2923_; lean_object* v___x_2925_; 
v___x_2923_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2913_, v_b_2914_, v_tail_2918_);
if (v_isShared_2921_ == 0)
{
lean_ctor_set(v___x_2920_, 2, v___x_2923_);
v___x_2925_ = v___x_2920_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v_key_2916_);
lean_ctor_set(v_reuseFailAlloc_2926_, 1, v_value_2917_);
lean_ctor_set(v_reuseFailAlloc_2926_, 2, v___x_2923_);
v___x_2925_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
return v___x_2925_;
}
}
else
{
lean_object* v___x_2928_; 
lean_dec(v_value_2917_);
lean_dec(v_key_2916_);
if (v_isShared_2921_ == 0)
{
lean_ctor_set(v___x_2920_, 1, v_b_2914_);
lean_ctor_set(v___x_2920_, 0, v_a_2913_);
v___x_2928_ = v___x_2920_;
goto v_reusejp_2927_;
}
else
{
lean_object* v_reuseFailAlloc_2929_; 
v_reuseFailAlloc_2929_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2929_, 0, v_a_2913_);
lean_ctor_set(v_reuseFailAlloc_2929_, 1, v_b_2914_);
lean_ctor_set(v_reuseFailAlloc_2929_, 2, v_tail_2918_);
v___x_2928_ = v_reuseFailAlloc_2929_;
goto v_reusejp_2927_;
}
v_reusejp_2927_:
{
return v___x_2928_;
}
}
}
}
else
{
lean_dec(v_b_2914_);
lean_dec_ref(v_a_2913_);
return v_x_2915_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(lean_object* v_x_2931_, lean_object* v_x_2932_){
_start:
{
if (!lean_is_scalar(v_x_2932_))
{
lean_object* v_key_2933_; lean_object* v_value_2934_; lean_object* v_tail_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2958_; 
v_key_2933_ = lean_ctor_get(v_x_2932_, 0);
v_value_2934_ = lean_ctor_get(v_x_2932_, 1);
v_tail_2935_ = lean_ctor_get(v_x_2932_, 2);
v_isSharedCheck_2958_ = !lean_is_exclusive(v_x_2932_);
if (v_isSharedCheck_2958_ == 0)
{
v___x_2937_ = v_x_2932_;
v_isShared_2938_ = v_isSharedCheck_2958_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_tail_2935_);
lean_inc(v_value_2934_);
lean_inc(v_key_2933_);
lean_dec(v_x_2932_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2958_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___x_2939_; uint64_t v___x_2940_; uint64_t v___x_2941_; uint64_t v___x_2942_; uint64_t v_fold_2943_; uint64_t v___x_2944_; uint64_t v___x_2945_; uint64_t v___x_2946_; size_t v___x_2947_; size_t v___x_2948_; size_t v___x_2949_; size_t v___x_2950_; size_t v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2954_; 
v___x_2939_ = lean_array_get_size(v_x_2931_);
v___x_2940_ = lean_string_hash(v_key_2933_);
v___x_2941_ = 32ULL;
v___x_2942_ = lean_uint64_shift_right(v___x_2940_, v___x_2941_);
v_fold_2943_ = lean_uint64_xor(v___x_2940_, v___x_2942_);
v___x_2944_ = 16ULL;
v___x_2945_ = lean_uint64_shift_right(v_fold_2943_, v___x_2944_);
v___x_2946_ = lean_uint64_xor(v_fold_2943_, v___x_2945_);
v___x_2947_ = lean_uint64_to_usize(v___x_2946_);
v___x_2948_ = lean_usize_of_nat(v___x_2939_);
v___x_2949_ = ((size_t)1ULL);
v___x_2950_ = lean_usize_sub(v___x_2948_, v___x_2949_);
v___x_2951_ = lean_usize_land(v___x_2947_, v___x_2950_);
v___x_2952_ = lean_array_uget_borrowed(v_x_2931_, v___x_2951_);
lean_inc(v___x_2952_);
if (v_isShared_2938_ == 0)
{
lean_ctor_set(v___x_2937_, 2, v___x_2952_);
v___x_2954_ = v___x_2937_;
goto v_reusejp_2953_;
}
else
{
lean_object* v_reuseFailAlloc_2957_; 
v_reuseFailAlloc_2957_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2957_, 0, v_key_2933_);
lean_ctor_set(v_reuseFailAlloc_2957_, 1, v_value_2934_);
lean_ctor_set(v_reuseFailAlloc_2957_, 2, v___x_2952_);
v___x_2954_ = v_reuseFailAlloc_2957_;
goto v_reusejp_2953_;
}
v_reusejp_2953_:
{
lean_object* v___x_2955_; 
v___x_2955_ = lean_array_uset(v_x_2931_, v___x_2951_, v___x_2954_);
v_x_2931_ = v___x_2955_;
v_x_2932_ = v_tail_2935_;
goto _start;
}
}
}
else
{
return v_x_2931_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(lean_object* v_i_2959_, lean_object* v_source_2960_, lean_object* v_target_2961_){
_start:
{
lean_object* v___x_2962_; uint8_t v___x_2963_; 
v___x_2962_ = lean_array_get_size(v_source_2960_);
v___x_2963_ = lean_nat_dec_lt(v_i_2959_, v___x_2962_);
if (v___x_2963_ == 0)
{
lean_dec_ref(v_source_2960_);
lean_dec(v_i_2959_);
return v_target_2961_;
}
else
{
lean_object* v_xs_2964_; lean_object* v_es_2965_; lean_object* v___x_2966_; lean_object* v_source_2967_; lean_object* v_target_2968_; lean_object* v___x_2969_; lean_object* v___x_2970_; 
v_xs_2964_ = lean_ensure_exclusive_array(v_source_2960_);
v_es_2965_ = lean_array_fget_borrowed(v_xs_2964_, v_i_2959_);
v___x_2966_ = lean_box(0);
v_source_2967_ = lean_array_fset_exclusive_no_dec(v_xs_2964_, v_i_2959_, v___x_2966_);
v_target_2968_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_target_2961_, v_es_2965_);
v___x_2969_ = lean_unsigned_to_nat(1u);
v___x_2970_ = lean_nat_add(v_i_2959_, v___x_2969_);
lean_dec(v_i_2959_);
v_i_2959_ = v___x_2970_;
v_source_2960_ = v_source_2967_;
v_target_2961_ = v_target_2968_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(lean_object* v_data_2972_){
_start:
{
lean_object* v___x_2973_; lean_object* v___x_2974_; lean_object* v_nbuckets_2975_; lean_object* v___x_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; lean_object* v___x_2979_; lean_object* v___x_2980_; 
v___x_2973_ = lean_array_get_size(v_data_2972_);
v___x_2974_ = lean_unsigned_to_nat(2u);
v_nbuckets_2975_ = lean_nat_mul(v___x_2973_, v___x_2974_);
v___x_2976_ = lean_unsigned_to_nat(0u);
v___x_2977_ = lean_box(0);
v___x_2978_ = lean_mk_array(v_nbuckets_2975_, v___x_2977_);
v___x_2979_ = lean_array_propagate_mark(v_data_2972_, v___x_2978_);
v___x_2980_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v___x_2976_, v_data_2972_, v___x_2979_);
return v___x_2980_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(lean_object* v_a_2981_, lean_object* v_x_2982_){
_start:
{
if (!lean_is_scalar(v_x_2982_))
{
lean_object* v_key_2984_; lean_object* v_tail_2985_; uint8_t v___x_2986_; 
v_key_2984_ = lean_ctor_get(v_x_2982_, 0);
v_tail_2985_ = lean_ctor_get(v_x_2982_, 2);
v___x_2986_ = lean_string_dec_eq(v_key_2984_, v_a_2981_);
if (v___x_2986_ == 0)
{
v_x_2982_ = v_tail_2985_;
goto _start;
}
else
{
return v___x_2986_;
}
}
else
{
uint8_t v___x_2983_; 
v___x_2983_ = 0;
return v___x_2983_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg___boxed(lean_object* v_a_2988_, lean_object* v_x_2989_){
_start:
{
uint8_t v_res_2990_; lean_object* v_r_2991_; 
v_res_2990_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2988_, v_x_2989_);
lean_dec(v_x_2989_);
lean_dec_ref(v_a_2988_);
v_r_2991_ = lean_box(v_res_2990_);
return v_r_2991_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(lean_object* v_m_2992_, lean_object* v_a_2993_, lean_object* v_b_2994_){
_start:
{
lean_object* v_size_2995_; lean_object* v_buckets_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3039_; 
v_size_2995_ = lean_ctor_get(v_m_2992_, 0);
v_buckets_2996_ = lean_ctor_get(v_m_2992_, 1);
v_isSharedCheck_3039_ = !lean_is_exclusive(v_m_2992_);
if (v_isSharedCheck_3039_ == 0)
{
v___x_2998_ = v_m_2992_;
v_isShared_2999_ = v_isSharedCheck_3039_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_buckets_2996_);
lean_inc(v_size_2995_);
lean_dec(v_m_2992_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3039_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
lean_object* v___x_3000_; uint64_t v___x_3001_; uint64_t v___x_3002_; uint64_t v___x_3003_; uint64_t v_fold_3004_; uint64_t v___x_3005_; uint64_t v___x_3006_; uint64_t v___x_3007_; size_t v___x_3008_; size_t v___x_3009_; size_t v___x_3010_; size_t v___x_3011_; size_t v___x_3012_; lean_object* v_bkt_3013_; uint8_t v___x_3014_; 
v___x_3000_ = lean_array_get_size(v_buckets_2996_);
v___x_3001_ = lean_string_hash(v_a_2993_);
v___x_3002_ = 32ULL;
v___x_3003_ = lean_uint64_shift_right(v___x_3001_, v___x_3002_);
v_fold_3004_ = lean_uint64_xor(v___x_3001_, v___x_3003_);
v___x_3005_ = 16ULL;
v___x_3006_ = lean_uint64_shift_right(v_fold_3004_, v___x_3005_);
v___x_3007_ = lean_uint64_xor(v_fold_3004_, v___x_3006_);
v___x_3008_ = lean_uint64_to_usize(v___x_3007_);
v___x_3009_ = lean_usize_of_nat(v___x_3000_);
v___x_3010_ = ((size_t)1ULL);
v___x_3011_ = lean_usize_sub(v___x_3009_, v___x_3010_);
v___x_3012_ = lean_usize_land(v___x_3008_, v___x_3011_);
v_bkt_3013_ = lean_array_uget_borrowed(v_buckets_2996_, v___x_3012_);
v___x_3014_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_2993_, v_bkt_3013_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v_size_x27_3016_; lean_object* v___x_3017_; lean_object* v_buckets_x27_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; uint8_t v___x_3024_; 
v___x_3015_ = lean_unsigned_to_nat(1u);
v_size_x27_3016_ = lean_nat_add(v_size_2995_, v___x_3015_);
lean_dec(v_size_2995_);
lean_inc(v_bkt_3013_);
v___x_3017_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3017_, 0, v_a_2993_);
lean_ctor_set(v___x_3017_, 1, v_b_2994_);
lean_ctor_set(v___x_3017_, 2, v_bkt_3013_);
v_buckets_x27_3018_ = lean_array_uset(v_buckets_2996_, v___x_3012_, v___x_3017_);
v___x_3019_ = lean_unsigned_to_nat(4u);
v___x_3020_ = lean_nat_mul(v_size_x27_3016_, v___x_3019_);
v___x_3021_ = lean_unsigned_to_nat(3u);
v___x_3022_ = lean_nat_div(v___x_3020_, v___x_3021_);
lean_dec(v___x_3020_);
v___x_3023_ = lean_array_get_size(v_buckets_x27_3018_);
v___x_3024_ = lean_nat_dec_le(v___x_3022_, v___x_3023_);
lean_dec(v___x_3022_);
if (v___x_3024_ == 0)
{
lean_object* v_val_3025_; lean_object* v___x_3027_; 
v_val_3025_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_buckets_x27_3018_);
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 1, v_val_3025_);
lean_ctor_set(v___x_2998_, 0, v_size_x27_3016_);
v___x_3027_ = v___x_2998_;
goto v_reusejp_3026_;
}
else
{
lean_object* v_reuseFailAlloc_3028_; 
v_reuseFailAlloc_3028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3028_, 0, v_size_x27_3016_);
lean_ctor_set(v_reuseFailAlloc_3028_, 1, v_val_3025_);
v___x_3027_ = v_reuseFailAlloc_3028_;
goto v_reusejp_3026_;
}
v_reusejp_3026_:
{
return v___x_3027_;
}
}
else
{
lean_object* v___x_3030_; 
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 1, v_buckets_x27_3018_);
lean_ctor_set(v___x_2998_, 0, v_size_x27_3016_);
v___x_3030_ = v___x_2998_;
goto v_reusejp_3029_;
}
else
{
lean_object* v_reuseFailAlloc_3031_; 
v_reuseFailAlloc_3031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3031_, 0, v_size_x27_3016_);
lean_ctor_set(v_reuseFailAlloc_3031_, 1, v_buckets_x27_3018_);
v___x_3030_ = v_reuseFailAlloc_3031_;
goto v_reusejp_3029_;
}
v_reusejp_3029_:
{
return v___x_3030_;
}
}
}
else
{
lean_object* v___x_3032_; lean_object* v_buckets_x27_3033_; lean_object* v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3037_; 
lean_inc(v_bkt_3013_);
v___x_3032_ = lean_box(0);
v_buckets_x27_3033_ = lean_array_uset(v_buckets_2996_, v___x_3012_, v___x_3032_);
v___x_3034_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_2993_, v_b_2994_, v_bkt_3013_);
v___x_3035_ = lean_array_uset(v_buckets_x27_3033_, v___x_3012_, v___x_3034_);
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 1, v___x_3035_);
v___x_3037_ = v___x_2998_;
goto v_reusejp_3036_;
}
else
{
lean_object* v_reuseFailAlloc_3038_; 
v_reuseFailAlloc_3038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3038_, 0, v_size_2995_);
lean_ctor_set(v_reuseFailAlloc_3038_, 1, v___x_3035_);
v___x_3037_ = v_reuseFailAlloc_3038_;
goto v_reusejp_3036_;
}
v_reusejp_3036_:
{
return v___x_3037_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(lean_object* v_a_3040_, lean_object* v_x_3041_){
_start:
{
if (!lean_is_scalar(v_x_3041_))
{
lean_object* v_key_3043_; lean_object* v_value_3044_; lean_object* v_tail_3045_; uint8_t v___x_3046_; 
v_key_3043_ = lean_ctor_get(v_x_3041_, 0);
v_value_3044_ = lean_ctor_get(v_x_3041_, 1);
v_tail_3045_ = lean_ctor_get(v_x_3041_, 2);
v___x_3046_ = lean_string_dec_eq(v_key_3043_, v_a_3040_);
if (v___x_3046_ == 0)
{
v_x_3041_ = v_tail_3045_;
goto _start;
}
else
{
lean_object* v___x_3048_; 
lean_inc(v_value_3044_);
v___x_3048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3048_, 0, v_value_3044_);
return v___x_3048_;
}
}
else
{
lean_object* v___x_3042_; 
v___x_3042_ = lean_box(0);
return v___x_3042_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg___boxed(lean_object* v_a_3049_, lean_object* v_x_3050_){
_start:
{
lean_object* v_res_3051_; 
v_res_3051_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_3049_, v_x_3050_);
lean_dec(v_x_3050_);
lean_dec_ref(v_a_3049_);
return v_res_3051_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(lean_object* v_m_3052_, lean_object* v_a_3053_){
_start:
{
lean_object* v_buckets_3054_; lean_object* v___x_3055_; uint64_t v___x_3056_; uint64_t v___x_3057_; uint64_t v___x_3058_; uint64_t v_fold_3059_; uint64_t v___x_3060_; uint64_t v___x_3061_; uint64_t v___x_3062_; size_t v___x_3063_; size_t v___x_3064_; size_t v___x_3065_; size_t v___x_3066_; size_t v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
v_buckets_3054_ = lean_ctor_get(v_m_3052_, 1);
v___x_3055_ = lean_array_get_size(v_buckets_3054_);
v___x_3056_ = lean_string_hash(v_a_3053_);
v___x_3057_ = 32ULL;
v___x_3058_ = lean_uint64_shift_right(v___x_3056_, v___x_3057_);
v_fold_3059_ = lean_uint64_xor(v___x_3056_, v___x_3058_);
v___x_3060_ = 16ULL;
v___x_3061_ = lean_uint64_shift_right(v_fold_3059_, v___x_3060_);
v___x_3062_ = lean_uint64_xor(v_fold_3059_, v___x_3061_);
v___x_3063_ = lean_uint64_to_usize(v___x_3062_);
v___x_3064_ = lean_usize_of_nat(v___x_3055_);
v___x_3065_ = ((size_t)1ULL);
v___x_3066_ = lean_usize_sub(v___x_3064_, v___x_3065_);
v___x_3067_ = lean_usize_land(v___x_3063_, v___x_3066_);
v___x_3068_ = lean_array_uget_borrowed(v_buckets_3054_, v___x_3067_);
v___x_3069_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_3053_, v___x_3068_);
return v___x_3069_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg___boxed(lean_object* v_m_3070_, lean_object* v_a_3071_){
_start:
{
lean_object* v_res_3072_; 
v_res_3072_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_3070_, v_a_3071_);
lean_dec_ref(v_a_3071_);
lean_dec_ref(v_m_3070_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(lean_object* v_histogram_3073_, lean_object* v_index_3074_, lean_object* v_val_3075_){
_start:
{
lean_object* v___x_3076_; 
v___x_3076_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_3073_, v_val_3075_);
if (!lean_is_scalar(v___x_3076_))
{
lean_object* v_val_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3104_; 
v_val_3083_ = lean_ctor_get(v___x_3076_, 0);
v_isSharedCheck_3104_ = !lean_is_exclusive(v___x_3076_);
if (v_isSharedCheck_3104_ == 0)
{
v___x_3085_ = v___x_3076_;
v_isShared_3086_ = v_isSharedCheck_3104_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_val_3083_);
lean_dec(v___x_3076_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3104_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v_leftCount_3087_; lean_object* v_rightCount_3088_; lean_object* v_rightIndex_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3102_; 
v_leftCount_3087_ = lean_ctor_get(v_val_3083_, 0);
v_rightCount_3088_ = lean_ctor_get(v_val_3083_, 2);
v_rightIndex_3089_ = lean_ctor_get(v_val_3083_, 3);
v_isSharedCheck_3102_ = !lean_is_exclusive(v_val_3083_);
if (v_isSharedCheck_3102_ == 0)
{
lean_object* v_unused_3103_; 
v_unused_3103_ = lean_ctor_get(v_val_3083_, 1);
lean_dec(v_unused_3103_);
v___x_3091_ = v_val_3083_;
v_isShared_3092_ = v_isSharedCheck_3102_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_rightIndex_3089_);
lean_inc(v_rightCount_3088_);
lean_inc(v_leftCount_3087_);
lean_dec(v_val_3083_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3102_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3096_; 
v___x_3093_ = lean_unsigned_to_nat(1u);
v___x_3094_ = lean_nat_add(v_leftCount_3087_, v___x_3093_);
lean_dec(v_leftCount_3087_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 0, v_index_3074_);
v___x_3096_ = v___x_3085_;
goto v_reusejp_3095_;
}
else
{
lean_object* v_reuseFailAlloc_3101_; 
v_reuseFailAlloc_3101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3101_, 0, v_index_3074_);
v___x_3096_ = v_reuseFailAlloc_3101_;
goto v_reusejp_3095_;
}
v_reusejp_3095_:
{
lean_object* v___x_3098_; 
if (v_isShared_3092_ == 0)
{
lean_ctor_set(v___x_3091_, 1, v___x_3096_);
lean_ctor_set(v___x_3091_, 0, v___x_3094_);
v___x_3098_ = v___x_3091_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v___x_3094_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v___x_3096_);
lean_ctor_set(v_reuseFailAlloc_3100_, 2, v_rightCount_3088_);
lean_ctor_set(v_reuseFailAlloc_3100_, 3, v_rightIndex_3089_);
v___x_3098_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
lean_object* v___x_3099_; 
v___x_3099_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3073_, v_val_3075_, v___x_3098_);
return v___x_3099_;
}
}
}
}
}
else
{
lean_object* v___x_3077_; lean_object* v___x_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; lean_object* v___x_3082_; 
v___x_3077_ = lean_unsigned_to_nat(1u);
v___x_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3078_, 0, v_index_3074_);
v___x_3079_ = lean_unsigned_to_nat(0u);
v___x_3080_ = lean_box(0);
v___x_3081_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3077_);
lean_ctor_set(v___x_3081_, 1, v___x_3078_);
lean_ctor_set(v___x_3081_, 2, v___x_3079_);
lean_ctor_set(v___x_3081_, 3, v___x_3080_);
v___x_3082_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3073_, v_val_3075_, v___x_3081_);
return v___x_3082_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(lean_object* v_upperBound_3105_, lean_object* v_fst_3106_, lean_object* v___x_3107_, lean_object* v_fst_3108_, lean_object* v_a_3109_, lean_object* v_b_3110_){
_start:
{
uint8_t v___x_3111_; 
v___x_3111_ = lean_nat_dec_lt(v_a_3109_, v_upperBound_3105_);
if (v___x_3111_ == 0)
{
lean_dec(v_a_3109_);
return v_b_3110_;
}
else
{
lean_object* v___x_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3112_ = l_Subarray_get___redArg(v_fst_3108_, v_a_3109_);
lean_inc(v_a_3109_);
v___x_3113_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_b_3110_, v_a_3109_, v___x_3112_);
v___x_3114_ = lean_unsigned_to_nat(1u);
v___x_3115_ = lean_nat_add(v_a_3109_, v___x_3114_);
lean_dec(v_a_3109_);
v_a_3109_ = v___x_3115_;
v_b_3110_ = v___x_3113_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg___boxed(lean_object* v_upperBound_3117_, lean_object* v_fst_3118_, lean_object* v___x_3119_, lean_object* v_fst_3120_, lean_object* v_a_3121_, lean_object* v_b_3122_){
_start:
{
lean_object* v_res_3123_; 
v_res_3123_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_3117_, v_fst_3118_, v___x_3119_, v_fst_3120_, v_a_3121_, v_b_3122_);
lean_dec_ref(v_fst_3120_);
lean_dec(v___x_3119_);
lean_dec_ref(v_fst_3118_);
lean_dec(v_upperBound_3117_);
return v_res_3123_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(lean_object* v_as_x27_3124_, lean_object* v_b_3125_){
_start:
{
if (!lean_is_scalar(v_as_x27_3124_))
{
lean_object* v_head_3126_; lean_object* v_snd_3127_; lean_object* v_leftIndex_3128_; 
v_head_3126_ = lean_ctor_get(v_as_x27_3124_, 0);
v_snd_3127_ = lean_ctor_get(v_head_3126_, 1);
v_leftIndex_3128_ = lean_ctor_get(v_snd_3127_, 1);
if (lean_obj_tag(v_leftIndex_3128_) == 1)
{
lean_object* v_rightIndex_3129_; 
v_rightIndex_3129_ = lean_ctor_get(v_snd_3127_, 3);
if (lean_obj_tag(v_rightIndex_3129_) == 1)
{
if (!lean_is_scalar(v_b_3125_))
{
lean_object* v_val_3142_; lean_object* v_tail_3143_; lean_object* v_fst_3144_; lean_object* v_leftCount_3145_; lean_object* v_rightCount_3146_; lean_object* v_val_3147_; lean_object* v_val_3148_; lean_object* v_fst_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3170_; 
v_val_3142_ = lean_ctor_get(v_b_3125_, 0);
lean_inc(v_val_3142_);
v_tail_3143_ = lean_ctor_get(v_as_x27_3124_, 1);
v_fst_3144_ = lean_ctor_get(v_head_3126_, 0);
v_leftCount_3145_ = lean_ctor_get(v_snd_3127_, 0);
v_rightCount_3146_ = lean_ctor_get(v_snd_3127_, 2);
v_val_3147_ = lean_ctor_get(v_leftIndex_3128_, 0);
v_val_3148_ = lean_ctor_get(v_rightIndex_3129_, 0);
v_fst_3149_ = lean_ctor_get(v_val_3142_, 0);
v_isSharedCheck_3170_ = !lean_is_exclusive(v_val_3142_);
if (v_isSharedCheck_3170_ == 0)
{
lean_object* v_unused_3171_; 
v_unused_3171_ = lean_ctor_get(v_val_3142_, 1);
lean_dec(v_unused_3171_);
v___x_3151_ = v_val_3142_;
v_isShared_3152_ = v_isSharedCheck_3170_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_fst_3149_);
lean_dec(v_val_3142_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3170_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v___x_3153_; uint8_t v___x_3154_; 
v___x_3153_ = lean_nat_add(v_leftCount_3145_, v_rightCount_3146_);
v___x_3154_ = lean_nat_dec_lt(v___x_3153_, v_fst_3149_);
lean_dec(v_fst_3149_);
if (v___x_3154_ == 0)
{
lean_dec(v___x_3153_);
lean_del_object(v___x_3151_);
v_as_x27_3124_ = v_tail_3143_;
goto _start;
}
else
{
lean_object* v___x_3157_; uint8_t v_isShared_3158_; uint8_t v_isSharedCheck_3168_; 
v_isSharedCheck_3168_ = !lean_is_exclusive(v_b_3125_);
if (v_isSharedCheck_3168_ == 0)
{
lean_object* v_unused_3169_; 
v_unused_3169_ = lean_ctor_get(v_b_3125_, 0);
lean_dec(v_unused_3169_);
v___x_3157_ = v_b_3125_;
v_isShared_3158_ = v_isSharedCheck_3168_;
goto v_resetjp_3156_;
}
else
{
lean_dec(v_b_3125_);
v___x_3157_ = lean_box(0);
v_isShared_3158_ = v_isSharedCheck_3168_;
goto v_resetjp_3156_;
}
v_resetjp_3156_:
{
lean_object* v___x_3160_; 
lean_inc(v_val_3148_);
lean_inc(v_val_3147_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 1, v_val_3148_);
lean_ctor_set(v___x_3151_, 0, v_val_3147_);
v___x_3160_ = v___x_3151_;
goto v_reusejp_3159_;
}
else
{
lean_object* v_reuseFailAlloc_3167_; 
v_reuseFailAlloc_3167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3167_, 0, v_val_3147_);
lean_ctor_set(v_reuseFailAlloc_3167_, 1, v_val_3148_);
v___x_3160_ = v_reuseFailAlloc_3167_;
goto v_reusejp_3159_;
}
v_reusejp_3159_:
{
lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3164_; 
lean_inc(v_fst_3144_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v_fst_3144_);
lean_ctor_set(v___x_3161_, 1, v___x_3160_);
v___x_3162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3153_);
lean_ctor_set(v___x_3162_, 1, v___x_3161_);
if (v_isShared_3158_ == 0)
{
lean_ctor_set(v___x_3157_, 0, v___x_3162_);
v___x_3164_ = v___x_3157_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v___x_3162_);
v___x_3164_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
v_as_x27_3124_ = v_tail_3143_;
v_b_3125_ = v___x_3164_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_tail_3130_; lean_object* v_fst_3131_; lean_object* v_leftCount_3132_; lean_object* v_rightCount_3133_; lean_object* v_val_3134_; lean_object* v_val_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; 
v_tail_3130_ = lean_ctor_get(v_as_x27_3124_, 1);
v_fst_3131_ = lean_ctor_get(v_head_3126_, 0);
v_leftCount_3132_ = lean_ctor_get(v_snd_3127_, 0);
v_rightCount_3133_ = lean_ctor_get(v_snd_3127_, 2);
v_val_3134_ = lean_ctor_get(v_leftIndex_3128_, 0);
v_val_3135_ = lean_ctor_get(v_rightIndex_3129_, 0);
v___x_3136_ = lean_nat_add(v_leftCount_3132_, v_rightCount_3133_);
lean_inc(v_val_3135_);
lean_inc(v_val_3134_);
v___x_3137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3137_, 0, v_val_3134_);
lean_ctor_set(v___x_3137_, 1, v_val_3135_);
lean_inc(v_fst_3131_);
v___x_3138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3138_, 0, v_fst_3131_);
lean_ctor_set(v___x_3138_, 1, v___x_3137_);
v___x_3139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3139_, 0, v___x_3136_);
lean_ctor_set(v___x_3139_, 1, v___x_3138_);
v___x_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3140_, 0, v___x_3139_);
v_as_x27_3124_ = v_tail_3130_;
v_b_3125_ = v___x_3140_;
goto _start;
}
}
else
{
lean_object* v_tail_3172_; 
v_tail_3172_ = lean_ctor_get(v_as_x27_3124_, 1);
v_as_x27_3124_ = v_tail_3172_;
goto _start;
}
}
else
{
lean_object* v_tail_3174_; 
v_tail_3174_ = lean_ctor_get(v_as_x27_3124_, 1);
v_as_x27_3124_ = v_tail_3174_;
goto _start;
}
}
else
{
return v_b_3125_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg___boxed(lean_object* v_as_x27_3176_, lean_object* v_b_3177_){
_start:
{
lean_object* v_res_3178_; 
v_res_3178_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_3176_, v_b_3177_);
lean_dec(v_as_x27_3176_);
return v_res_3178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(lean_object* v_histogram_3179_, lean_object* v_index_3180_, lean_object* v_val_3181_){
_start:
{
lean_object* v___x_3182_; 
v___x_3182_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_histogram_3179_, v_val_3181_);
if (!lean_is_scalar(v___x_3182_))
{
lean_object* v_val_3189_; lean_object* v___x_3191_; uint8_t v_isShared_3192_; uint8_t v_isSharedCheck_3210_; 
v_val_3189_ = lean_ctor_get(v___x_3182_, 0);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3182_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3191_ = v___x_3182_;
v_isShared_3192_ = v_isSharedCheck_3210_;
goto v_resetjp_3190_;
}
else
{
lean_inc(v_val_3189_);
lean_dec(v___x_3182_);
v___x_3191_ = lean_box(0);
v_isShared_3192_ = v_isSharedCheck_3210_;
goto v_resetjp_3190_;
}
v_resetjp_3190_:
{
lean_object* v_leftCount_3193_; lean_object* v_leftIndex_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3207_; 
v_leftCount_3193_ = lean_ctor_get(v_val_3189_, 0);
v_leftIndex_3194_ = lean_ctor_get(v_val_3189_, 1);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_val_3189_);
if (v_isSharedCheck_3207_ == 0)
{
lean_object* v_unused_3208_; lean_object* v_unused_3209_; 
v_unused_3208_ = lean_ctor_get(v_val_3189_, 3);
lean_dec(v_unused_3208_);
v_unused_3209_ = lean_ctor_get(v_val_3189_, 2);
lean_dec(v_unused_3209_);
v___x_3196_ = v_val_3189_;
v_isShared_3197_ = v_isSharedCheck_3207_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_leftIndex_3194_);
lean_inc(v_leftCount_3193_);
lean_dec(v_val_3189_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3207_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3198_; lean_object* v___x_3199_; lean_object* v___x_3201_; 
v___x_3198_ = lean_unsigned_to_nat(1u);
v___x_3199_ = lean_nat_add(v_leftCount_3193_, v___x_3198_);
if (v_isShared_3192_ == 0)
{
lean_ctor_set(v___x_3191_, 0, v_index_3180_);
v___x_3201_ = v___x_3191_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v_index_3180_);
v___x_3201_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3203_; 
if (v_isShared_3197_ == 0)
{
lean_ctor_set(v___x_3196_, 3, v___x_3201_);
lean_ctor_set(v___x_3196_, 2, v___x_3199_);
v___x_3203_ = v___x_3196_;
goto v_reusejp_3202_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_leftCount_3193_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v_leftIndex_3194_);
lean_ctor_set(v_reuseFailAlloc_3205_, 2, v___x_3199_);
lean_ctor_set(v_reuseFailAlloc_3205_, 3, v___x_3201_);
v___x_3203_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3202_;
}
v_reusejp_3202_:
{
lean_object* v___x_3204_; 
v___x_3204_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3179_, v_val_3181_, v___x_3203_);
return v___x_3204_;
}
}
}
}
}
else
{
lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3188_; 
v___x_3183_ = lean_unsigned_to_nat(0u);
v___x_3184_ = lean_box(0);
v___x_3185_ = lean_unsigned_to_nat(1u);
v___x_3186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3186_, 0, v_index_3180_);
v___x_3187_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3183_);
lean_ctor_set(v___x_3187_, 1, v___x_3184_);
lean_ctor_set(v___x_3187_, 2, v___x_3185_);
lean_ctor_set(v___x_3187_, 3, v___x_3186_);
v___x_3188_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_histogram_3179_, v_val_3181_, v___x_3187_);
return v___x_3188_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(lean_object* v_upperBound_3211_, lean_object* v___x_3212_, lean_object* v_fst_3213_, lean_object* v___x_3214_, lean_object* v_a_3215_, lean_object* v_b_3216_){
_start:
{
uint8_t v___x_3217_; 
v___x_3217_ = lean_nat_dec_lt(v_a_3215_, v_upperBound_3211_);
if (v___x_3217_ == 0)
{
lean_dec(v_a_3215_);
return v_b_3216_;
}
else
{
lean_object* v___x_3218_; lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3218_ = l_Subarray_get___redArg(v_fst_3213_, v_a_3215_);
lean_inc(v_a_3215_);
v___x_3219_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_b_3216_, v_a_3215_, v___x_3218_);
v___x_3220_ = lean_unsigned_to_nat(1u);
v___x_3221_ = lean_nat_add(v_a_3215_, v___x_3220_);
lean_dec(v_a_3215_);
v_a_3215_ = v___x_3221_;
v_b_3216_ = v___x_3219_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg___boxed(lean_object* v_upperBound_3223_, lean_object* v___x_3224_, lean_object* v_fst_3225_, lean_object* v___x_3226_, lean_object* v_a_3227_, lean_object* v_b_3228_){
_start:
{
lean_object* v_res_3229_; 
v_res_3229_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3223_, v___x_3224_, v_fst_3225_, v___x_3226_, v_a_3227_, v_b_3228_);
lean_dec(v___x_3226_);
lean_dec_ref(v_fst_3225_);
lean_dec(v___x_3224_);
lean_dec(v_upperBound_3223_);
return v_res_3229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(lean_object* v_a_3230_, lean_object* v_b_3231_){
_start:
{
lean_object* v_array_3232_; lean_object* v_start_3233_; lean_object* v_stop_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3247_; 
v_array_3232_ = lean_ctor_get(v_a_3230_, 0);
v_start_3233_ = lean_ctor_get(v_a_3230_, 1);
v_stop_3234_ = lean_ctor_get(v_a_3230_, 2);
v_isSharedCheck_3247_ = !lean_is_exclusive(v_a_3230_);
if (v_isSharedCheck_3247_ == 0)
{
v___x_3236_ = v_a_3230_;
v_isShared_3237_ = v_isSharedCheck_3247_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_stop_3234_);
lean_inc(v_start_3233_);
lean_inc(v_array_3232_);
lean_dec(v_a_3230_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3247_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
uint8_t v___x_3238_; 
v___x_3238_ = lean_nat_dec_lt(v_start_3233_, v_stop_3234_);
if (v___x_3238_ == 0)
{
lean_del_object(v___x_3236_);
lean_dec(v_stop_3234_);
lean_dec(v_start_3233_);
lean_dec_ref(v_array_3232_);
return v_b_3231_;
}
else
{
lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3242_; 
v___x_3239_ = lean_unsigned_to_nat(1u);
v___x_3240_ = lean_nat_add(v_start_3233_, v___x_3239_);
lean_inc_ref(v_array_3232_);
if (v_isShared_3237_ == 0)
{
lean_ctor_set(v___x_3236_, 1, v___x_3240_);
v___x_3242_ = v___x_3236_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_array_3232_);
lean_ctor_set(v_reuseFailAlloc_3246_, 1, v___x_3240_);
lean_ctor_set(v_reuseFailAlloc_3246_, 2, v_stop_3234_);
v___x_3242_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
lean_object* v___x_3243_; lean_object* v___x_3244_; 
v___x_3243_ = lean_array_fget(v_array_3232_, v_start_3233_);
lean_dec(v_start_3233_);
lean_dec_ref(v_array_3232_);
v___x_3244_ = lean_array_push(v_b_3231_, v___x_3243_);
v_a_3230_ = v___x_3242_;
v_b_3231_ = v___x_3244_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(lean_object* v_left_3248_, lean_object* v_right_3249_, lean_object* v_i_3250_){
_start:
{
lean_object* v_start_3251_; lean_object* v_stop_3252_; lean_object* v___x_3253_; uint8_t v___x_3267_; 
v_start_3251_ = lean_ctor_get(v_left_3248_, 1);
v_stop_3252_ = lean_ctor_get(v_left_3248_, 2);
v___x_3253_ = lean_nat_sub(v_stop_3252_, v_start_3251_);
v___x_3267_ = lean_nat_dec_lt(v_i_3250_, v___x_3253_);
if (v___x_3267_ == 0)
{
goto v___jp_3254_;
}
else
{
lean_object* v_start_3268_; lean_object* v_stop_3269_; lean_object* v___x_3270_; uint8_t v___x_3271_; 
v_start_3268_ = lean_ctor_get(v_right_3249_, 1);
v_stop_3269_ = lean_ctor_get(v_right_3249_, 2);
v___x_3270_ = lean_nat_sub(v_stop_3269_, v_start_3268_);
v___x_3271_ = lean_nat_dec_lt(v_i_3250_, v___x_3270_);
if (v___x_3271_ == 0)
{
lean_dec(v___x_3270_);
goto v___jp_3254_;
}
else
{
lean_object* v___x_3272_; lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; uint8_t v___x_3279_; 
v___x_3272_ = lean_nat_sub(v___x_3253_, v_i_3250_);
lean_dec(v___x_3253_);
v___x_3273_ = lean_unsigned_to_nat(1u);
v___x_3274_ = lean_nat_sub(v___x_3272_, v___x_3273_);
v___x_3275_ = l_Subarray_get___redArg(v_left_3248_, v___x_3274_);
lean_dec(v___x_3274_);
v___x_3276_ = lean_nat_sub(v___x_3270_, v_i_3250_);
lean_dec(v___x_3270_);
v___x_3277_ = lean_nat_sub(v___x_3276_, v___x_3273_);
v___x_3278_ = l_Subarray_get___redArg(v_right_3249_, v___x_3277_);
lean_dec(v___x_3277_);
v___x_3279_ = lean_string_dec_eq(v___x_3275_, v___x_3278_);
lean_dec(v___x_3278_);
lean_dec(v___x_3275_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
lean_dec(v_i_3250_);
lean_inc_ref(v_left_3248_);
v___x_3280_ = l_Subarray_take___redArg(v_left_3248_, v___x_3272_);
v___x_3281_ = l_Subarray_take___redArg(v_right_3249_, v___x_3276_);
lean_dec(v___x_3276_);
v___x_3282_ = l_Subarray_drop___redArg(v_left_3248_, v___x_3272_);
lean_dec(v___x_3272_);
v___x_3283_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3284_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3282_, v___x_3283_);
v___x_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3285_, 0, v___x_3281_);
lean_ctor_set(v___x_3285_, 1, v___x_3284_);
v___x_3286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3286_, 0, v___x_3280_);
lean_ctor_set(v___x_3286_, 1, v___x_3285_);
return v___x_3286_;
}
else
{
lean_object* v___x_3287_; 
lean_dec(v___x_3276_);
lean_dec(v___x_3272_);
v___x_3287_ = lean_nat_add(v_i_3250_, v___x_3273_);
lean_dec(v_i_3250_);
v_i_3250_ = v___x_3287_;
goto _start;
}
}
}
v___jp_3254_:
{
lean_object* v_start_3255_; lean_object* v_stop_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___x_3265_; lean_object* v___x_3266_; 
v_start_3255_ = lean_ctor_get(v_right_3249_, 1);
v_stop_3256_ = lean_ctor_get(v_right_3249_, 2);
v___x_3257_ = lean_nat_sub(v___x_3253_, v_i_3250_);
lean_dec(v___x_3253_);
lean_inc_ref(v_left_3248_);
v___x_3258_ = l_Subarray_take___redArg(v_left_3248_, v___x_3257_);
v___x_3259_ = lean_nat_sub(v_stop_3256_, v_start_3255_);
v___x_3260_ = lean_nat_sub(v___x_3259_, v_i_3250_);
lean_dec(v_i_3250_);
lean_dec(v___x_3259_);
v___x_3261_ = l_Subarray_take___redArg(v_right_3249_, v___x_3260_);
lean_dec(v___x_3260_);
v___x_3262_ = l_Subarray_drop___redArg(v_left_3248_, v___x_3257_);
lean_dec(v___x_3257_);
v___x_3263_ = ((lean_object*)(l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14___closed__0));
v___x_3264_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v___x_3262_, v___x_3263_);
v___x_3265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3265_, 0, v___x_3261_);
lean_ctor_set(v___x_3265_, 1, v___x_3264_);
v___x_3266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3258_);
lean_ctor_set(v___x_3266_, 1, v___x_3265_);
return v___x_3266_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(lean_object* v_left_3289_, lean_object* v_right_3290_){
_start:
{
lean_object* v___x_3291_; lean_object* v___x_3292_; 
v___x_3291_ = lean_unsigned_to_nat(0u);
v___x_3292_ = l___private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20(v_left_3289_, v_right_3290_, v___x_3291_);
return v___x_3292_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0(void){
_start:
{
lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; 
v___x_3293_ = lean_box(0);
v___x_3294_ = lean_unsigned_to_nat(16u);
v___x_3295_ = lean_mk_array(v___x_3294_, v___x_3293_);
return v___x_3295_;
}
}
static lean_object* _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1(void){
_start:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v_hist_3298_; 
v___x_3296_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__0);
v___x_3297_ = lean_unsigned_to_nat(0u);
v_hist_3298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_hist_3298_, 0, v___x_3297_);
lean_ctor_set(v_hist_3298_, 1, v___x_3296_);
return v_hist_3298_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(lean_object* v_left_3299_, lean_object* v_right_3300_){
_start:
{
lean_object* v___x_3301_; lean_object* v_snd_3302_; lean_object* v_fst_3303_; lean_object* v_fst_3304_; lean_object* v_snd_3305_; lean_object* v___x_3306_; lean_object* v_snd_3307_; lean_object* v_fst_3308_; lean_object* v_fst_3309_; lean_object* v_snd_3310_; lean_object* v_start_3311_; lean_object* v_stop_3312_; lean_object* v___x_3313_; lean_object* v_hist_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v_start_3317_; lean_object* v_stop_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v_buckets_3321_; lean_object* v___x_3322_; lean_object* v___y_3324_; lean_object* v___x_3350_; lean_object* v___x_3351_; uint8_t v___x_3352_; 
v___x_3301_ = l_Lean_Diff_matchPrefix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__14(v_left_3299_, v_right_3300_);
v_snd_3302_ = lean_ctor_get(v___x_3301_, 1);
lean_inc(v_snd_3302_);
v_fst_3303_ = lean_ctor_get(v___x_3301_, 0);
lean_inc(v_fst_3303_);
lean_dec_ref(v___x_3301_);
v_fst_3304_ = lean_ctor_get(v_snd_3302_, 0);
lean_inc(v_fst_3304_);
v_snd_3305_ = lean_ctor_get(v_snd_3302_, 1);
lean_inc(v_snd_3305_);
lean_dec(v_snd_3302_);
v___x_3306_ = l_Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15(v_fst_3304_, v_snd_3305_);
v_snd_3307_ = lean_ctor_get(v___x_3306_, 1);
lean_inc(v_snd_3307_);
v_fst_3308_ = lean_ctor_get(v___x_3306_, 0);
lean_inc(v_fst_3308_);
lean_dec_ref(v___x_3306_);
v_fst_3309_ = lean_ctor_get(v_snd_3307_, 0);
lean_inc(v_fst_3309_);
v_snd_3310_ = lean_ctor_get(v_snd_3307_, 1);
lean_inc(v_snd_3310_);
lean_dec(v_snd_3307_);
v_start_3311_ = lean_ctor_get(v_fst_3308_, 1);
v_stop_3312_ = lean_ctor_get(v_fst_3308_, 2);
v___x_3313_ = lean_unsigned_to_nat(0u);
v_hist_3314_ = lean_obj_once(&l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1, &l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1_once, _init_l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12___closed__1);
v___x_3315_ = lean_nat_sub(v_stop_3312_, v_start_3311_);
v___x_3316_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v___x_3315_, v_fst_3309_, v___x_3315_, v_fst_3308_, v___x_3313_, v_hist_3314_);
v_start_3317_ = lean_ctor_get(v_fst_3309_, 1);
v_stop_3318_ = lean_ctor_get(v_fst_3309_, 2);
v___x_3319_ = lean_nat_sub(v_stop_3318_, v_start_3317_);
v___x_3320_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v___x_3319_, v___x_3319_, v_fst_3309_, v___x_3315_, v___x_3313_, v___x_3316_);
lean_dec(v___x_3315_);
lean_dec(v___x_3319_);
v_buckets_3321_ = lean_ctor_get(v___x_3320_, 1);
lean_inc_ref(v_buckets_3321_);
lean_dec_ref(v___x_3320_);
v___x_3322_ = lean_box(0);
v___x_3350_ = lean_box(0);
v___x_3351_ = lean_array_get_size(v_buckets_3321_);
v___x_3352_ = lean_nat_dec_lt(v___x_3313_, v___x_3351_);
if (v___x_3352_ == 0)
{
lean_dec_ref(v_buckets_3321_);
v___y_3324_ = v___x_3350_;
goto v___jp_3323_;
}
else
{
size_t v___x_3353_; size_t v___x_3354_; lean_object* v___x_3355_; 
v___x_3353_ = lean_usize_of_nat(v___x_3351_);
v___x_3354_ = ((size_t)0ULL);
v___x_3355_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__18(v_buckets_3321_, v___x_3353_, v___x_3354_, v___x_3350_);
lean_dec_ref(v_buckets_3321_);
v___y_3324_ = v___x_3355_;
goto v___jp_3323_;
}
v___jp_3323_:
{
lean_object* v___x_3325_; 
v___x_3325_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v___y_3324_, v___x_3322_);
lean_dec(v___y_3324_);
if (lean_obj_tag(v___x_3325_) == 1)
{
lean_object* v_val_3326_; lean_object* v_snd_3327_; lean_object* v_snd_3328_; lean_object* v_fst_3329_; lean_object* v_fst_3330_; lean_object* v_snd_3331_; lean_object* v___x_3332_; lean_object* v_fst_3333_; lean_object* v_snd_3334_; lean_object* v___x_3335_; lean_object* v_fst_3336_; lean_object* v_snd_3337_; lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
v_val_3326_ = lean_ctor_get(v___x_3325_, 0);
lean_inc(v_val_3326_);
lean_dec_ref_known(v___x_3325_, 1);
v_snd_3327_ = lean_ctor_get(v_val_3326_, 1);
lean_inc(v_snd_3327_);
lean_dec(v_val_3326_);
v_snd_3328_ = lean_ctor_get(v_snd_3327_, 1);
lean_inc(v_snd_3328_);
v_fst_3329_ = lean_ctor_get(v_snd_3327_, 0);
lean_inc(v_fst_3329_);
lean_dec(v_snd_3327_);
v_fst_3330_ = lean_ctor_get(v_snd_3328_, 0);
lean_inc(v_fst_3330_);
v_snd_3331_ = lean_ctor_get(v_snd_3328_, 1);
lean_inc(v_snd_3331_);
lean_dec(v_snd_3328_);
v___x_3332_ = l_Subarray_split___redArg(v_fst_3308_, v_fst_3330_);
lean_dec(v_fst_3330_);
v_fst_3333_ = lean_ctor_get(v___x_3332_, 0);
lean_inc(v_fst_3333_);
v_snd_3334_ = lean_ctor_get(v___x_3332_, 1);
lean_inc(v_snd_3334_);
lean_dec_ref(v___x_3332_);
v___x_3335_ = l_Subarray_split___redArg(v_fst_3309_, v_snd_3331_);
lean_dec(v_snd_3331_);
v_fst_3336_ = lean_ctor_get(v___x_3335_, 0);
lean_inc(v_fst_3336_);
v_snd_3337_ = lean_ctor_get(v___x_3335_, 1);
lean_inc(v_snd_3337_);
lean_dec_ref(v___x_3335_);
v___x_3338_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v_fst_3333_, v_fst_3336_);
v___x_3339_ = l_Array_append___redArg(v_fst_3303_, v___x_3338_);
lean_dec_ref(v___x_3338_);
v___x_3340_ = lean_unsigned_to_nat(1u);
v___x_3341_ = lean_mk_empty_array_with_capacity(v___x_3340_);
v___x_3342_ = lean_array_push(v___x_3341_, v_fst_3329_);
v___x_3343_ = l_Array_append___redArg(v___x_3339_, v___x_3342_);
lean_dec_ref(v___x_3342_);
v___x_3344_ = l_Subarray_drop___redArg(v_snd_3334_, v___x_3340_);
v___x_3345_ = l_Subarray_drop___redArg(v_snd_3337_, v___x_3340_);
v___x_3346_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3344_, v___x_3345_);
v___x_3347_ = l_Array_append___redArg(v___x_3343_, v___x_3346_);
lean_dec_ref(v___x_3346_);
v___x_3348_ = l_Array_append___redArg(v___x_3347_, v_snd_3310_);
lean_dec(v_snd_3310_);
return v___x_3348_;
}
else
{
lean_object* v___x_3349_; 
lean_dec(v___x_3325_);
lean_dec(v_fst_3309_);
lean_dec(v_fst_3308_);
v___x_3349_ = l_Array_append___redArg(v_fst_3303_, v_snd_3310_);
lean_dec(v_snd_3310_);
return v___x_3349_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(size_t v_sz_3356_, size_t v_i_3357_, lean_object* v_bs_3358_){
_start:
{
uint8_t v___x_3359_; 
v___x_3359_ = lean_usize_dec_lt(v_i_3357_, v_sz_3356_);
if (v___x_3359_ == 0)
{
return v_bs_3358_;
}
else
{
lean_object* v_v_3360_; lean_object* v___x_3361_; lean_object* v_bs_x27_3362_; uint8_t v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; size_t v___x_3366_; size_t v___x_3367_; lean_object* v___x_3368_; 
v_v_3360_ = lean_array_uget(v_bs_3358_, v_i_3357_);
v___x_3361_ = lean_unsigned_to_nat(0u);
v_bs_x27_3362_ = lean_array_uset(v_bs_3358_, v_i_3357_, v___x_3361_);
v___x_3363_ = 1;
v___x_3364_ = lean_box(v___x_3363_);
v___x_3365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3365_, 0, v___x_3364_);
lean_ctor_set(v___x_3365_, 1, v_v_3360_);
v___x_3366_ = ((size_t)1ULL);
v___x_3367_ = lean_usize_add(v_i_3357_, v___x_3366_);
v___x_3368_ = lean_array_uset(v_bs_x27_3362_, v_i_3357_, v___x_3365_);
v_i_3357_ = v___x_3367_;
v_bs_3358_ = v___x_3368_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16___boxed(lean_object* v_sz_3370_, lean_object* v_i_3371_, lean_object* v_bs_3372_){
_start:
{
size_t v_sz_boxed_3373_; size_t v_i_boxed_3374_; lean_object* v_res_3375_; 
v_sz_boxed_3373_ = lean_unbox_usize(v_sz_3370_);
lean_dec(v_sz_3370_);
v_i_boxed_3374_ = lean_unbox_usize(v_i_3371_);
lean_dec(v_i_3371_);
v_res_3375_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_boxed_3373_, v_i_boxed_3374_, v_bs_3372_);
return v_res_3375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(lean_object* v_original_3383_, lean_object* v_edited_3384_){
_start:
{
lean_object* v_i_3385_; lean_object* v___x_3386_; uint8_t v___x_3387_; 
v_i_3385_ = lean_unsigned_to_nat(0u);
v___x_3386_ = lean_array_get_size(v_original_3383_);
v___x_3387_ = lean_nat_dec_lt(v_i_3385_, v___x_3386_);
if (v___x_3387_ == 0)
{
size_t v_sz_3388_; size_t v___x_3389_; lean_object* v___x_3390_; 
lean_dec_ref(v_original_3383_);
v_sz_3388_ = lean_array_size(v_edited_3384_);
v___x_3389_ = ((size_t)0ULL);
v___x_3390_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__17(v_sz_3388_, v___x_3389_, v_edited_3384_);
return v___x_3390_;
}
else
{
lean_object* v___x_3391_; uint8_t v___x_3392_; 
v___x_3391_ = lean_array_get_size(v_edited_3384_);
v___x_3392_ = lean_nat_dec_lt(v_i_3385_, v___x_3391_);
if (v___x_3392_ == 0)
{
size_t v_sz_3393_; size_t v___x_3394_; lean_object* v___x_3395_; 
lean_dec_ref(v_edited_3384_);
v_sz_3393_ = lean_array_size(v_original_3383_);
v___x_3394_ = ((size_t)0ULL);
v___x_3395_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__16(v_sz_3393_, v___x_3394_, v_original_3383_);
return v___x_3395_;
}
else
{
lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v_ds_3398_; lean_object* v___x_3399_; size_t v_sz_3400_; size_t v___x_3401_; lean_object* v___x_3402_; lean_object* v_snd_3403_; lean_object* v_fst_3404_; lean_object* v_fst_3405_; lean_object* v_snd_3406_; lean_object* v___x_3408_; uint8_t v_isShared_3409_; uint8_t v_isSharedCheck_3425_; 
lean_inc_ref(v_original_3383_);
v___x_3396_ = l_Array_toSubarray___redArg(v_original_3383_, v_i_3385_, v___x_3386_);
lean_inc_ref(v_edited_3384_);
v___x_3397_ = l_Array_toSubarray___redArg(v_edited_3384_, v_i_3385_, v___x_3391_);
v_ds_3398_ = l_Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12(v___x_3396_, v___x_3397_);
v___x_3399_ = ((lean_object*)(l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7___closed__2));
v_sz_3400_ = lean_array_size(v_ds_3398_);
v___x_3401_ = ((size_t)0ULL);
v___x_3402_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__13(v___x_3391_, v_edited_3384_, v___x_3386_, v_original_3383_, v_ds_3398_, v_sz_3400_, v___x_3401_, v___x_3399_);
lean_dec_ref(v_ds_3398_);
v_snd_3403_ = lean_ctor_get(v___x_3402_, 1);
lean_inc(v_snd_3403_);
v_fst_3404_ = lean_ctor_get(v___x_3402_, 0);
lean_inc(v_fst_3404_);
lean_dec_ref(v___x_3402_);
v_fst_3405_ = lean_ctor_get(v_snd_3403_, 0);
v_snd_3406_ = lean_ctor_get(v_snd_3403_, 1);
v_isSharedCheck_3425_ = !lean_is_exclusive(v_snd_3403_);
if (v_isSharedCheck_3425_ == 0)
{
v___x_3408_ = v_snd_3403_;
v_isShared_3409_ = v_isSharedCheck_3425_;
goto v_resetjp_3407_;
}
else
{
lean_inc(v_snd_3406_);
lean_inc(v_fst_3405_);
lean_dec(v_snd_3403_);
v___x_3408_ = lean_box(0);
v_isShared_3409_ = v_isSharedCheck_3425_;
goto v_resetjp_3407_;
}
v_resetjp_3407_:
{
lean_object* v___x_3411_; 
if (v_isShared_3409_ == 0)
{
lean_ctor_set(v___x_3408_, 1, v_fst_3405_);
lean_ctor_set(v___x_3408_, 0, v_fst_3404_);
v___x_3411_ = v___x_3408_;
goto v_reusejp_3410_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v_fst_3404_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_fst_3405_);
v___x_3411_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3410_;
}
v_reusejp_3410_:
{
lean_object* v___x_3412_; lean_object* v_fst_3413_; lean_object* v___x_3415_; uint8_t v_isShared_3416_; uint8_t v_isSharedCheck_3422_; 
v___x_3412_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3386_, v_original_3383_, v___x_3411_);
lean_dec_ref(v_original_3383_);
v_fst_3413_ = lean_ctor_get(v___x_3412_, 0);
v_isSharedCheck_3422_ = !lean_is_exclusive(v___x_3412_);
if (v_isSharedCheck_3422_ == 0)
{
lean_object* v_unused_3423_; 
v_unused_3423_ = lean_ctor_get(v___x_3412_, 1);
lean_dec(v_unused_3423_);
v___x_3415_ = v___x_3412_;
v_isShared_3416_ = v_isSharedCheck_3422_;
goto v_resetjp_3414_;
}
else
{
lean_inc(v_fst_3413_);
lean_dec(v___x_3412_);
v___x_3415_ = lean_box(0);
v_isShared_3416_ = v_isSharedCheck_3422_;
goto v_resetjp_3414_;
}
v_resetjp_3414_:
{
lean_object* v___x_3418_; 
if (v_isShared_3416_ == 0)
{
lean_ctor_set(v___x_3415_, 1, v_snd_3406_);
v___x_3418_ = v___x_3415_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v_fst_3413_);
lean_ctor_set(v_reuseFailAlloc_3421_, 1, v_snd_3406_);
v___x_3418_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
lean_object* v___x_3419_; lean_object* v_fst_3420_; 
v___x_3419_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3391_, v_edited_3384_, v___x_3418_);
lean_dec_ref(v_edited_3384_);
v_fst_3420_ = lean_ctor_get(v___x_3419_, 0);
lean_inc(v_fst_3420_);
lean_dec_ref(v___x_3419_);
return v_fst_3420_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(lean_object* v___y_3426_, lean_object* v_x_3427_, lean_object* v_x_3428_){
_start:
{
if (!lean_is_scalar(v_x_3427_))
{
lean_object* v_head_3432_; lean_object* v_tail_3433_; lean_object* v___x_3435_; uint8_t v_isShared_3436_; uint8_t v_isSharedCheck_3442_; 
v_head_3432_ = lean_ctor_get(v_x_3427_, 0);
v_tail_3433_ = lean_ctor_get(v_x_3427_, 1);
v_isSharedCheck_3442_ = !lean_is_exclusive(v_x_3427_);
if (v_isSharedCheck_3442_ == 0)
{
v___x_3435_ = v_x_3427_;
v_isShared_3436_ = v_isSharedCheck_3442_;
goto v_resetjp_3434_;
}
else
{
lean_inc(v_tail_3433_);
lean_inc(v_head_3432_);
lean_dec(v_x_3427_);
v___x_3435_ = lean_box(0);
v_isShared_3436_ = v_isSharedCheck_3442_;
goto v_resetjp_3434_;
}
v_resetjp_3434_:
{
lean_object* v___x_3437_; lean_object* v___x_3439_; 
v___x_3437_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString(v_head_3432_, v___y_3426_);
if (v_isShared_3436_ == 0)
{
lean_ctor_set(v___x_3435_, 1, v_x_3428_);
lean_ctor_set(v___x_3435_, 0, v___x_3437_);
v___x_3439_ = v___x_3435_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3441_; 
v_reuseFailAlloc_3441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3441_, 0, v___x_3437_);
lean_ctor_set(v_reuseFailAlloc_3441_, 1, v_x_3428_);
v___x_3439_ = v_reuseFailAlloc_3441_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
v_x_3427_ = v_tail_3433_;
v_x_3428_ = v___x_3439_;
goto _start;
}
}
}
else
{
lean_object* v___x_3430_; lean_object* v___x_3431_; 
v___x_3430_ = l_List_reverse___redArg(v_x_3428_);
v___x_3431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3431_, 0, v___x_3430_);
return v___x_3431_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg___boxed(lean_object* v___y_3443_, lean_object* v_x_3444_, lean_object* v_x_3445_, lean_object* v___y_3446_){
_start:
{
lean_object* v_res_3447_; 
v_res_3447_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3443_, v_x_3444_, v_x_3445_);
lean_dec(v___y_3443_);
return v_res_3447_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3(void){
_start:
{
lean_object* v___x_3453_; lean_object* v___x_3454_; 
v___x_3453_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__2));
v___x_3454_ = l_Lean_stringToMessageData(v___x_3453_);
return v___x_3454_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5(void){
_start:
{
lean_object* v___x_3456_; lean_object* v___x_3457_; 
v___x_3456_ = l_Lean_MessageLog_empty;
v___x_3457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3457_, 0, v___x_3456_);
lean_ctor_set(v___x_3457_, 1, v___x_3456_);
return v___x_3457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(lean_object* v_x_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_){
_start:
{
lean_object* v___x_3468_; uint8_t v___x_3469_; 
v___x_3468_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
lean_inc(v_x_3464_);
v___x_3469_ = l_Lean_Syntax_isOfKind(v_x_3464_, v___x_3468_);
if (v___x_3469_ == 0)
{
lean_object* v___x_3470_; 
lean_dec(v_x_3464_);
v___x_3470_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3470_;
}
else
{
lean_object* v___x_3471_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3506_; lean_object* v___y_3507_; lean_object* v___y_3508_; lean_object* v___y_3509_; lean_object* v___y_3510_; lean_object* v___y_3511_; uint8_t v___y_3512_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; uint8_t v___y_3580_; lean_object* v___y_3581_; uint8_t v___y_3582_; uint8_t v___y_3583_; lean_object* v___y_3584_; lean_object* v___y_3585_; lean_object* v___y_3586_; lean_object* v___y_3587_; lean_object* v___y_3588_; lean_object* v___y_3618_; lean_object* v___y_3619_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3682_; lean_object* v___y_3683_; lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v_dc_x3f_3701_; lean_object* v___y_3702_; lean_object* v___y_3703_; lean_object* v___x_3720_; lean_object* v___x_3721_; uint8_t v___x_3722_; 
v___x_3471_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_3720_ = lean_unsigned_to_nat(0u);
v___x_3721_ = l_Lean_Syntax_getArg(v_x_3464_, v___x_3720_);
v___x_3722_ = l_Lean_Syntax_isNone(v___x_3721_);
if (v___x_3722_ == 0)
{
lean_object* v___x_3723_; uint8_t v___x_3724_; 
v___x_3723_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_3721_);
v___x_3724_ = l_Lean_Syntax_matchesNull(v___x_3721_, v___x_3723_);
if (v___x_3724_ == 0)
{
lean_object* v___x_3725_; 
lean_dec(v___x_3721_);
lean_dec(v_x_3464_);
v___x_3725_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3725_;
}
else
{
lean_object* v_dc_x3f_3726_; lean_object* v___x_3727_; uint8_t v___x_3728_; 
v_dc_x3f_3726_ = l_Lean_Syntax_getArg(v___x_3721_, v___x_3720_);
lean_dec(v___x_3721_);
v___x_3727_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__7));
lean_inc(v_dc_x3f_3726_);
v___x_3728_ = l_Lean_Syntax_isOfKind(v_dc_x3f_3726_, v___x_3727_);
if (v___x_3728_ == 0)
{
lean_object* v___x_3729_; 
lean_dec(v_dc_x3f_3726_);
lean_dec(v_x_3464_);
v___x_3729_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_3729_;
}
else
{
lean_object* v___x_3730_; 
v___x_3730_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3730_, 0, v_dc_x3f_3726_);
v_dc_x3f_3701_ = v___x_3730_;
v___y_3702_ = v_a_3465_;
v___y_3703_ = v_a_3466_;
goto v___jp_3700_;
}
}
}
else
{
lean_object* v___x_3731_; 
lean_dec(v___x_3721_);
v___x_3731_ = lean_box(0);
v_dc_x3f_3701_ = v___x_3731_;
v___y_3702_ = v_a_3465_;
v___y_3703_ = v_a_3466_;
goto v___jp_3700_;
}
v___jp_3472_:
{
lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; 
v___x_3478_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__3);
v___x_3479_ = l_Lean_stringToMessageData(v___y_3477_);
v___x_3480_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3480_, 0, v___x_3478_);
lean_ctor_set(v___x_3480_, 1, v___x_3479_);
v___x_3481_ = l_Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2(v___y_3476_, v___x_3480_, v___y_3474_, v___y_3473_);
lean_dec(v___y_3476_);
if (lean_ptr_tag(v___x_3481_) == 0)
{
lean_object* v___x_3483_; uint8_t v_isShared_3484_; uint8_t v_isSharedCheck_3501_; 
v_isSharedCheck_3501_ = !lean_is_exclusive(v___x_3481_);
if (v_isSharedCheck_3501_ == 0)
{
lean_object* v_unused_3502_; 
v_unused_3502_ = lean_ctor_get(v___x_3481_, 0);
lean_dec(v_unused_3502_);
v___x_3483_ = v___x_3481_;
v_isShared_3484_ = v_isSharedCheck_3501_;
goto v_resetjp_3482_;
}
else
{
lean_dec(v___x_3481_);
v___x_3483_ = lean_box(0);
v_isShared_3484_ = v_isSharedCheck_3501_;
goto v_resetjp_3482_;
}
v_resetjp_3482_:
{
lean_object* v___x_3485_; 
v___x_3485_ = l_Lean_Elab_Command_getRef___redArg(v___y_3474_);
if (lean_ptr_tag(v___x_3485_) == 0)
{
lean_object* v_a_3486_; lean_object* v___x_3487_; lean_object* v___x_3488_; lean_object* v___x_3490_; 
v_a_3486_ = lean_ctor_get(v___x_3485_, 0);
lean_inc(v_a_3486_);
lean_dec_ref_known(v___x_3485_, 1);
v___x_3487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3471_);
lean_ctor_set(v___x_3487_, 1, v___y_3475_);
v___x_3488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3488_, 0, v_a_3486_);
lean_ctor_set(v___x_3488_, 1, v___x_3487_);
if (v_isShared_3484_ == 0)
{
lean_ctor_set_tag(v___x_3483_, 10);
lean_ctor_set(v___x_3483_, 0, v___x_3488_);
v___x_3490_ = v___x_3483_;
goto v_reusejp_3489_;
}
else
{
lean_object* v_reuseFailAlloc_3492_; 
v_reuseFailAlloc_3492_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3492_, 0, v___x_3488_);
v___x_3490_ = v_reuseFailAlloc_3492_;
goto v_reusejp_3489_;
}
v_reusejp_3489_:
{
lean_object* v___x_3491_; 
v___x_3491_ = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3(v___x_3490_, v___y_3474_, v___y_3473_);
return v___x_3491_;
}
}
else
{
lean_object* v_a_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3500_; 
lean_del_object(v___x_3483_);
lean_dec_ref(v___y_3475_);
v_a_3493_ = lean_ctor_get(v___x_3485_, 0);
v_isSharedCheck_3500_ = !lean_is_exclusive(v___x_3485_);
if (v_isSharedCheck_3500_ == 0)
{
v___x_3495_ = v___x_3485_;
v_isShared_3496_ = v_isSharedCheck_3500_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_a_3493_);
lean_dec(v___x_3485_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3500_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v___x_3498_; 
if (v_isShared_3496_ == 0)
{
v___x_3498_ = v___x_3495_;
goto v_reusejp_3497_;
}
else
{
lean_object* v_reuseFailAlloc_3499_; 
v_reuseFailAlloc_3499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3499_, 0, v_a_3493_);
v___x_3498_ = v_reuseFailAlloc_3499_;
goto v_reusejp_3497_;
}
v_reusejp_3497_:
{
return v___x_3498_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_3475_);
return v___x_3481_;
}
}
v___jp_3503_:
{
if (v___y_3512_ == 0)
{
lean_object* v___x_3513_; lean_object* v_env_3514_; lean_object* v_scopes_3515_; lean_object* v_usedQuotCtxts_3516_; lean_object* v_nextMacroScope_3517_; lean_object* v_maxRecDepth_3518_; lean_object* v_ngen_3519_; lean_object* v_auxDeclNGen_3520_; lean_object* v_infoState_3521_; lean_object* v_traceState_3522_; lean_object* v_snapshotTasks_3523_; lean_object* v_prevLinterStates_3524_; lean_object* v_codeQualityEntryTasks_3525_; lean_object* v___x_3527_; uint8_t v_isShared_3528_; uint8_t v_isSharedCheck_3550_; 
lean_dec(v___y_3510_);
v___x_3513_ = lean_st_ref_take(v___y_3504_);
v_env_3514_ = lean_ctor_get(v___x_3513_, 0);
v_scopes_3515_ = lean_ctor_get(v___x_3513_, 2);
v_usedQuotCtxts_3516_ = lean_ctor_get(v___x_3513_, 3);
v_nextMacroScope_3517_ = lean_ctor_get(v___x_3513_, 4);
v_maxRecDepth_3518_ = lean_ctor_get(v___x_3513_, 5);
v_ngen_3519_ = lean_ctor_get(v___x_3513_, 6);
v_auxDeclNGen_3520_ = lean_ctor_get(v___x_3513_, 7);
v_infoState_3521_ = lean_ctor_get(v___x_3513_, 8);
v_traceState_3522_ = lean_ctor_get(v___x_3513_, 9);
v_snapshotTasks_3523_ = lean_ctor_get(v___x_3513_, 10);
v_prevLinterStates_3524_ = lean_ctor_get(v___x_3513_, 11);
v_codeQualityEntryTasks_3525_ = lean_ctor_get(v___x_3513_, 12);
v_isSharedCheck_3550_ = !lean_is_exclusive(v___x_3513_);
if (v_isSharedCheck_3550_ == 0)
{
lean_object* v_unused_3551_; 
v_unused_3551_ = lean_ctor_get(v___x_3513_, 1);
lean_dec(v_unused_3551_);
v___x_3527_ = v___x_3513_;
v_isShared_3528_ = v_isSharedCheck_3550_;
goto v_resetjp_3526_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3525_);
lean_inc(v_prevLinterStates_3524_);
lean_inc(v_snapshotTasks_3523_);
lean_inc(v_traceState_3522_);
lean_inc(v_infoState_3521_);
lean_inc(v_auxDeclNGen_3520_);
lean_inc(v_ngen_3519_);
lean_inc(v_maxRecDepth_3518_);
lean_inc(v_nextMacroScope_3517_);
lean_inc(v_usedQuotCtxts_3516_);
lean_inc(v_scopes_3515_);
lean_inc(v_env_3514_);
lean_dec(v___x_3513_);
v___x_3527_ = lean_box(0);
v_isShared_3528_ = v_isSharedCheck_3550_;
goto v_resetjp_3526_;
}
v_resetjp_3526_:
{
lean_object* v___x_3530_; 
if (v_isShared_3528_ == 0)
{
lean_ctor_set(v___x_3527_, 1, v___y_3508_);
v___x_3530_ = v___x_3527_;
goto v_reusejp_3529_;
}
else
{
lean_object* v_reuseFailAlloc_3549_; 
v_reuseFailAlloc_3549_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3549_, 0, v_env_3514_);
lean_ctor_set(v_reuseFailAlloc_3549_, 1, v___y_3508_);
lean_ctor_set(v_reuseFailAlloc_3549_, 2, v_scopes_3515_);
lean_ctor_set(v_reuseFailAlloc_3549_, 3, v_usedQuotCtxts_3516_);
lean_ctor_set(v_reuseFailAlloc_3549_, 4, v_nextMacroScope_3517_);
lean_ctor_set(v_reuseFailAlloc_3549_, 5, v_maxRecDepth_3518_);
lean_ctor_set(v_reuseFailAlloc_3549_, 6, v_ngen_3519_);
lean_ctor_set(v_reuseFailAlloc_3549_, 7, v_auxDeclNGen_3520_);
lean_ctor_set(v_reuseFailAlloc_3549_, 8, v_infoState_3521_);
lean_ctor_set(v_reuseFailAlloc_3549_, 9, v_traceState_3522_);
lean_ctor_set(v_reuseFailAlloc_3549_, 10, v_snapshotTasks_3523_);
lean_ctor_set(v_reuseFailAlloc_3549_, 11, v_prevLinterStates_3524_);
lean_ctor_set(v_reuseFailAlloc_3549_, 12, v_codeQualityEntryTasks_3525_);
v___x_3530_ = v_reuseFailAlloc_3549_;
goto v_reusejp_3529_;
}
v_reusejp_3529_:
{
lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v_scopes_3534_; lean_object* v___x_3535_; lean_object* v_opts_3536_; lean_object* v___x_3537_; uint8_t v___x_3538_; 
v___x_3531_ = lean_st_ref_put(v___y_3504_, v___x_3530_);
v___x_3532_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_3533_ = lean_st_ref_get(v___y_3504_);
v_scopes_3534_ = lean_ctor_get(v___x_3533_, 2);
lean_inc(v_scopes_3534_);
lean_dec(v___x_3533_);
v___x_3535_ = l_List_head_x21___redArg(v___x_3532_, v_scopes_3534_);
lean_dec(v_scopes_3534_);
v_opts_3536_ = lean_ctor_get(v___x_3535_, 1);
lean_inc_ref(v_opts_3536_);
lean_dec(v___x_3535_);
v___x_3537_ = l_Lean_guard__msgs_diff;
v___x_3538_ = l_Lean_Option_get___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__4(v_opts_3536_, v___x_3537_);
lean_dec_ref(v_opts_3536_);
if (v___x_3538_ == 0)
{
lean_dec_ref(v___y_3509_);
lean_dec(v___y_3506_);
lean_inc_ref(v___y_3507_);
v___y_3473_ = v___y_3504_;
v___y_3474_ = v___y_3505_;
v___y_3475_ = v___y_3507_;
v___y_3476_ = v___y_3511_;
v___y_3477_ = v___y_3507_;
goto v___jp_3472_;
}
else
{
lean_object* v___x_3539_; lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; 
v___x_3539_ = lean_string_utf8_byte_size(v___y_3509_);
lean_inc(v___y_3506_);
lean_inc_ref(v___y_3509_);
v___x_3540_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3540_, 0, v___y_3509_);
lean_ctor_set(v___x_3540_, 1, v___y_3506_);
lean_ctor_set(v___x_3540_, 2, v___x_3539_);
v___x_3541_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0, &l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__5___closed__0);
v___x_3542_ = lean_mk_empty_array_with_capacity(v___y_3506_);
lean_inc_ref(v___x_3542_);
v___x_3543_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3509_, v___x_3540_, v___x_3539_, v___x_3541_, v___x_3542_);
lean_dec_ref_known(v___x_3540_, 3);
v___x_3544_ = lean_string_utf8_byte_size(v___y_3507_);
lean_inc_ref_n(v___y_3507_, 2);
v___x_3545_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3545_, 0, v___y_3507_);
lean_ctor_set(v___x_3545_, 1, v___y_3506_);
lean_ctor_set(v___x_3545_, 2, v___x_3544_);
v___x_3546_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___y_3507_, v___x_3545_, v___x_3544_, v___x_3541_, v___x_3542_);
lean_dec_ref_known(v___x_3545_, 3);
v___x_3547_ = l_Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7(v___x_3543_, v___x_3546_);
v___x_3548_ = l_Lean_Diff_linesToString___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__8(v___x_3547_);
lean_dec_ref(v___x_3547_);
v___y_3473_ = v___y_3504_;
v___y_3474_ = v___y_3505_;
v___y_3475_ = v___y_3507_;
v___y_3476_ = v___y_3511_;
v___y_3477_ = v___x_3548_;
goto v___jp_3472_;
}
}
}
}
else
{
lean_object* v___x_3552_; lean_object* v_env_3553_; lean_object* v_scopes_3554_; lean_object* v_usedQuotCtxts_3555_; lean_object* v_nextMacroScope_3556_; lean_object* v_maxRecDepth_3557_; lean_object* v_ngen_3558_; lean_object* v_auxDeclNGen_3559_; lean_object* v_infoState_3560_; lean_object* v_traceState_3561_; lean_object* v_snapshotTasks_3562_; lean_object* v_prevLinterStates_3563_; lean_object* v_codeQualityEntryTasks_3564_; lean_object* v___x_3566_; uint8_t v_isShared_3567_; uint8_t v_isSharedCheck_3574_; 
lean_dec(v___y_3511_);
lean_dec_ref(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec_ref(v___y_3507_);
lean_dec(v___y_3506_);
v___x_3552_ = lean_st_ref_take(v___y_3504_);
v_env_3553_ = lean_ctor_get(v___x_3552_, 0);
v_scopes_3554_ = lean_ctor_get(v___x_3552_, 2);
v_usedQuotCtxts_3555_ = lean_ctor_get(v___x_3552_, 3);
v_nextMacroScope_3556_ = lean_ctor_get(v___x_3552_, 4);
v_maxRecDepth_3557_ = lean_ctor_get(v___x_3552_, 5);
v_ngen_3558_ = lean_ctor_get(v___x_3552_, 6);
v_auxDeclNGen_3559_ = lean_ctor_get(v___x_3552_, 7);
v_infoState_3560_ = lean_ctor_get(v___x_3552_, 8);
v_traceState_3561_ = lean_ctor_get(v___x_3552_, 9);
v_snapshotTasks_3562_ = lean_ctor_get(v___x_3552_, 10);
v_prevLinterStates_3563_ = lean_ctor_get(v___x_3552_, 11);
v_codeQualityEntryTasks_3564_ = lean_ctor_get(v___x_3552_, 12);
v_isSharedCheck_3574_ = !lean_is_exclusive(v___x_3552_);
if (v_isSharedCheck_3574_ == 0)
{
lean_object* v_unused_3575_; 
v_unused_3575_ = lean_ctor_get(v___x_3552_, 1);
lean_dec(v_unused_3575_);
v___x_3566_ = v___x_3552_;
v_isShared_3567_ = v_isSharedCheck_3574_;
goto v_resetjp_3565_;
}
else
{
lean_inc(v_codeQualityEntryTasks_3564_);
lean_inc(v_prevLinterStates_3563_);
lean_inc(v_snapshotTasks_3562_);
lean_inc(v_traceState_3561_);
lean_inc(v_infoState_3560_);
lean_inc(v_auxDeclNGen_3559_);
lean_inc(v_ngen_3558_);
lean_inc(v_maxRecDepth_3557_);
lean_inc(v_nextMacroScope_3556_);
lean_inc(v_usedQuotCtxts_3555_);
lean_inc(v_scopes_3554_);
lean_inc(v_env_3553_);
lean_dec(v___x_3552_);
v___x_3566_ = lean_box(0);
v_isShared_3567_ = v_isSharedCheck_3574_;
goto v_resetjp_3565_;
}
v_resetjp_3565_:
{
lean_object* v___x_3568_; lean_object* v___x_3570_; 
v___x_3568_ = lean_box(0);
if (v_isShared_3567_ == 0)
{
lean_ctor_set(v___x_3566_, 1, v___y_3510_);
v___x_3570_ = v___x_3566_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3573_; 
v_reuseFailAlloc_3573_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_3573_, 0, v_env_3553_);
lean_ctor_set(v_reuseFailAlloc_3573_, 1, v___y_3510_);
lean_ctor_set(v_reuseFailAlloc_3573_, 2, v_scopes_3554_);
lean_ctor_set(v_reuseFailAlloc_3573_, 3, v_usedQuotCtxts_3555_);
lean_ctor_set(v_reuseFailAlloc_3573_, 4, v_nextMacroScope_3556_);
lean_ctor_set(v_reuseFailAlloc_3573_, 5, v_maxRecDepth_3557_);
lean_ctor_set(v_reuseFailAlloc_3573_, 6, v_ngen_3558_);
lean_ctor_set(v_reuseFailAlloc_3573_, 7, v_auxDeclNGen_3559_);
lean_ctor_set(v_reuseFailAlloc_3573_, 8, v_infoState_3560_);
lean_ctor_set(v_reuseFailAlloc_3573_, 9, v_traceState_3561_);
lean_ctor_set(v_reuseFailAlloc_3573_, 10, v_snapshotTasks_3562_);
lean_ctor_set(v_reuseFailAlloc_3573_, 11, v_prevLinterStates_3563_);
lean_ctor_set(v_reuseFailAlloc_3573_, 12, v_codeQualityEntryTasks_3564_);
v___x_3570_ = v_reuseFailAlloc_3573_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
v___x_3571_ = lean_st_ref_put(v___y_3504_, v___x_3570_);
v___x_3572_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3572_, 0, v___x_3568_);
return v___x_3572_;
}
}
}
}
v___jp_3576_:
{
lean_object* v___x_3589_; lean_object* v___x_3590_; lean_object* v___x_3591_; lean_object* v_a_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v_str_3599_; lean_object* v_startInclusive_3600_; lean_object* v_endExclusive_3601_; lean_object* v___x_3603_; uint8_t v_isShared_3604_; uint8_t v_isSharedCheck_3616_; 
v___x_3589_ = l_Lean_MessageLog_toList(v___y_3579_);
lean_dec(v___y_3579_);
v___x_3590_ = lean_box(0);
v___x_3591_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3588_, v___x_3589_, v___x_3590_);
lean_dec(v___y_3588_);
v_a_3592_ = lean_ctor_get(v___x_3591_, 0);
lean_inc(v_a_3592_);
lean_dec_ref(v___x_3591_);
v___x_3593_ = l_Lean_Elab_Tactic_GuardMsgs_MessageOrdering_apply(v___y_3583_, v_a_3592_);
v___x_3594_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__4));
v___x_3595_ = l_String_intercalate(v___x_3594_, v___x_3593_);
v___x_3596_ = lean_string_utf8_byte_size(v___x_3595_);
lean_inc(v___y_3581_);
v___x_3597_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3595_);
lean_ctor_set(v___x_3597_, 1, v___y_3581_);
lean_ctor_set(v___x_3597_, 2, v___x_3596_);
v___x_3598_ = l_String_Slice_trimAscii(v___x_3597_);
v_str_3599_ = lean_ctor_get(v___x_3598_, 0);
v_startInclusive_3600_ = lean_ctor_get(v___x_3598_, 1);
v_endExclusive_3601_ = lean_ctor_get(v___x_3598_, 2);
v_isSharedCheck_3616_ = !lean_is_exclusive(v___x_3598_);
if (v_isSharedCheck_3616_ == 0)
{
v___x_3603_ = v___x_3598_;
v_isShared_3604_ = v_isSharedCheck_3616_;
goto v_resetjp_3602_;
}
else
{
lean_inc(v_endExclusive_3601_);
lean_inc(v_startInclusive_3600_);
lean_inc(v_str_3599_);
lean_dec(v___x_3598_);
v___x_3603_ = lean_box(0);
v_isShared_3604_ = v_isSharedCheck_3616_;
goto v_resetjp_3602_;
}
v_resetjp_3602_:
{
lean_object* v___x_3605_; 
v___x_3605_ = lean_string_utf8_extract_fast(v_str_3599_, v_startInclusive_3600_, v_endExclusive_3601_);
lean_dec(v_endExclusive_3601_);
lean_dec(v_startInclusive_3600_);
lean_dec_ref(v_str_3599_);
if (v___y_3582_ == 0)
{
lean_object* v___x_3606_; lean_object* v___x_3607_; uint8_t v___x_3608_; 
lean_del_object(v___x_3603_);
lean_inc_ref(v___y_3585_);
v___x_3606_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3580_, v___y_3585_);
lean_inc_ref(v___x_3605_);
v___x_3607_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3580_, v___x_3605_);
v___x_3608_ = lean_string_dec_eq(v___x_3606_, v___x_3607_);
lean_dec_ref(v___x_3607_);
lean_dec_ref(v___x_3606_);
v___y_3504_ = v___y_3577_;
v___y_3505_ = v___y_3578_;
v___y_3506_ = v___y_3581_;
v___y_3507_ = v___x_3605_;
v___y_3508_ = v___y_3584_;
v___y_3509_ = v___y_3585_;
v___y_3510_ = v___y_3587_;
v___y_3511_ = v___y_3586_;
v___y_3512_ = v___x_3608_;
goto v___jp_3503_;
}
else
{
lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3613_; 
lean_inc_ref(v___x_3605_);
v___x_3609_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3580_, v___x_3605_);
lean_inc_ref(v___y_3585_);
v___x_3610_ = l_Lean_Elab_Tactic_GuardMsgs_WhitespaceMode_apply(v___y_3580_, v___y_3585_);
v___x_3611_ = lean_string_utf8_byte_size(v___x_3609_);
lean_inc(v___y_3581_);
if (v_isShared_3604_ == 0)
{
lean_ctor_set(v___x_3603_, 2, v___x_3611_);
lean_ctor_set(v___x_3603_, 1, v___y_3581_);
lean_ctor_set(v___x_3603_, 0, v___x_3609_);
v___x_3613_ = v___x_3603_;
goto v_reusejp_3612_;
}
else
{
lean_object* v_reuseFailAlloc_3615_; 
v_reuseFailAlloc_3615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3615_, 0, v___x_3609_);
lean_ctor_set(v_reuseFailAlloc_3615_, 1, v___y_3581_);
lean_ctor_set(v_reuseFailAlloc_3615_, 2, v___x_3611_);
v___x_3613_ = v_reuseFailAlloc_3615_;
goto v_reusejp_3612_;
}
v_reusejp_3612_:
{
uint8_t v___x_3614_; 
v___x_3614_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9(v___x_3610_, v___x_3613_);
lean_dec_ref(v___x_3613_);
v___y_3504_ = v___y_3577_;
v___y_3505_ = v___y_3578_;
v___y_3506_ = v___y_3581_;
v___y_3507_ = v___x_3605_;
v___y_3508_ = v___y_3584_;
v___y_3509_ = v___y_3585_;
v___y_3510_ = v___y_3587_;
v___y_3511_ = v___y_3586_;
v___y_3512_ = v___x_3614_;
goto v___jp_3503_;
}
}
}
}
v___jp_3617_:
{
lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v_str_3628_; lean_object* v_startInclusive_3629_; lean_object* v_endExclusive_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3624_ = lean_unsigned_to_nat(0u);
v___x_3625_ = lean_string_utf8_byte_size(v___y_3623_);
v___x_3626_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3626_, 0, v___y_3623_);
lean_ctor_set(v___x_3626_, 1, v___x_3624_);
lean_ctor_set(v___x_3626_, 2, v___x_3625_);
v___x_3627_ = l_String_Slice_trimAscii(v___x_3626_);
v_str_3628_ = lean_ctor_get(v___x_3627_, 0);
lean_inc_ref(v_str_3628_);
v_startInclusive_3629_ = lean_ctor_get(v___x_3627_, 1);
lean_inc(v_startInclusive_3629_);
v_endExclusive_3630_ = lean_ctor_get(v___x_3627_, 2);
lean_inc(v_endExclusive_3630_);
lean_dec_ref(v___x_3627_);
v___x_3631_ = lean_string_utf8_extract_fast(v_str_3628_, v_startInclusive_3629_, v_endExclusive_3630_);
lean_dec(v_endExclusive_3630_);
lean_dec(v_startInclusive_3629_);
lean_dec_ref(v_str_3628_);
v___x_3632_ = l_Lean_Elab_Tactic_GuardMsgs_removeTrailingWhitespaceMarker(v___x_3631_);
v___x_3633_ = l_Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsSpec(v___y_3620_, v___y_3619_, v___y_3618_);
if (lean_ptr_tag(v___x_3633_) == 0)
{
lean_object* v_a_3634_; lean_object* v_filterFn_3635_; uint8_t v_whitespace_3636_; uint8_t v_ordering_3637_; uint8_t v_reportPositions_3638_; uint8_t v_substring_3639_; lean_object* v___x_3640_; 
v_a_3634_ = lean_ctor_get(v___x_3633_, 0);
lean_inc(v_a_3634_);
lean_dec_ref_known(v___x_3633_, 1);
v_filterFn_3635_ = lean_ctor_get(v_a_3634_, 0);
lean_inc_ref(v_filterFn_3635_);
v_whitespace_3636_ = lean_ctor_get_uint8(v_a_3634_, sizeof(void*)*1);
v_ordering_3637_ = lean_ctor_get_uint8(v_a_3634_, sizeof(void*)*1 + 1);
v_reportPositions_3638_ = lean_ctor_get_uint8(v_a_3634_, sizeof(void*)*1 + 2);
v_substring_3639_ = lean_ctor_get_uint8(v_a_3634_, sizeof(void*)*1 + 3);
lean_dec(v_a_3634_);
v___x_3640_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___y_3621_, v___y_3619_, v___y_3618_);
if (lean_ptr_tag(v___x_3640_) == 0)
{
lean_object* v_a_3641_; lean_object* v___x_3642_; lean_object* v___x_3643_; lean_object* v___x_3644_; lean_object* v_a_3645_; 
v_a_3641_ = lean_ctor_get(v___x_3640_, 0);
lean_inc(v_a_3641_);
lean_dec_ref_known(v___x_3640_, 1);
v___x_3642_ = l_Lean_MessageLog_toList(v_a_3641_);
v___x_3643_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__5);
v___x_3644_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3635_, v___x_3642_, v___x_3643_);
lean_dec(v___x_3642_);
v_a_3645_ = lean_ctor_get(v___x_3644_, 0);
lean_inc(v_a_3645_);
lean_dec_ref(v___x_3644_);
if (v_reportPositions_3638_ == 0)
{
lean_object* v_fst_3646_; lean_object* v_snd_3647_; lean_object* v___x_3648_; 
v_fst_3646_ = lean_ctor_get(v_a_3645_, 0);
lean_inc(v_fst_3646_);
v_snd_3647_ = lean_ctor_get(v_a_3645_, 1);
lean_inc(v_snd_3647_);
lean_dec(v_a_3645_);
v___x_3648_ = lean_box(0);
v___y_3577_ = v___y_3618_;
v___y_3578_ = v___y_3619_;
v___y_3579_ = v_fst_3646_;
v___y_3580_ = v_whitespace_3636_;
v___y_3581_ = v___x_3624_;
v___y_3582_ = v_substring_3639_;
v___y_3583_ = v_ordering_3637_;
v___y_3584_ = v_a_3641_;
v___y_3585_ = v___x_3632_;
v___y_3586_ = v___y_3622_;
v___y_3587_ = v_snd_3647_;
v___y_3588_ = v___x_3648_;
goto v___jp_3576_;
}
else
{
lean_object* v_fst_3649_; lean_object* v_snd_3650_; uint8_t v___x_3651_; lean_object* v___x_3652_; 
v_fst_3649_ = lean_ctor_get(v_a_3645_, 0);
lean_inc(v_fst_3649_);
v_snd_3650_ = lean_ctor_get(v_a_3645_, 1);
lean_inc(v_snd_3650_);
lean_dec(v_a_3645_);
v___x_3651_ = 0;
v___x_3652_ = l_Lean_Syntax_getPos_x3f(v___y_3622_, v___x_3651_);
if (!lean_is_scalar(v___x_3652_))
{
lean_object* v_val_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3664_; 
v_val_3654_ = lean_ctor_get(v___x_3652_, 0);
v_isSharedCheck_3664_ = !lean_is_exclusive(v___x_3652_);
if (v_isSharedCheck_3664_ == 0)
{
v___x_3656_ = v___x_3652_;
v_isShared_3657_ = v_isSharedCheck_3664_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_val_3654_);
lean_dec(v___x_3652_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3664_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
lean_object* v_fileMap_3658_; lean_object* v___x_3659_; lean_object* v_line_3660_; lean_object* v___x_3662_; 
v_fileMap_3658_ = lean_ctor_get(v___y_3619_, 1);
lean_inc_ref(v_fileMap_3658_);
v___x_3659_ = l_Lean_FileMap_toPosition(v_fileMap_3658_, v_val_3654_);
lean_dec(v_val_3654_);
v_line_3660_ = lean_ctor_get(v___x_3659_, 0);
lean_inc(v_line_3660_);
lean_dec_ref(v___x_3659_);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 0, v_line_3660_);
v___x_3662_ = v___x_3656_;
goto v_reusejp_3661_;
}
else
{
lean_object* v_reuseFailAlloc_3663_; 
v_reuseFailAlloc_3663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3663_, 0, v_line_3660_);
v___x_3662_ = v_reuseFailAlloc_3663_;
goto v_reusejp_3661_;
}
v_reusejp_3661_:
{
v___y_3577_ = v___y_3618_;
v___y_3578_ = v___y_3619_;
v___y_3579_ = v_fst_3649_;
v___y_3580_ = v_whitespace_3636_;
v___y_3581_ = v___x_3624_;
v___y_3582_ = v_substring_3639_;
v___y_3583_ = v_ordering_3637_;
v___y_3584_ = v_a_3641_;
v___y_3585_ = v___x_3632_;
v___y_3586_ = v___y_3622_;
v___y_3587_ = v_snd_3650_;
v___y_3588_ = v___x_3662_;
goto v___jp_3576_;
}
}
}
else
{
lean_object* v___x_3653_; 
v___x_3653_ = lean_box(0);
v___y_3577_ = v___y_3618_;
v___y_3578_ = v___y_3619_;
v___y_3579_ = v_fst_3649_;
v___y_3580_ = v_whitespace_3636_;
v___y_3581_ = v___x_3624_;
v___y_3582_ = v_substring_3639_;
v___y_3583_ = v_ordering_3637_;
v___y_3584_ = v_a_3641_;
v___y_3585_ = v___x_3632_;
v___y_3586_ = v___y_3622_;
v___y_3587_ = v_snd_3650_;
v___y_3588_ = v___x_3653_;
goto v___jp_3576_;
}
}
}
else
{
lean_object* v_a_3665_; lean_object* v___x_3667_; uint8_t v_isShared_3668_; uint8_t v_isSharedCheck_3672_; 
lean_dec_ref(v_filterFn_3635_);
lean_dec_ref(v___x_3632_);
lean_dec(v___y_3622_);
v_a_3665_ = lean_ctor_get(v___x_3640_, 0);
v_isSharedCheck_3672_ = !lean_is_exclusive(v___x_3640_);
if (v_isSharedCheck_3672_ == 0)
{
v___x_3667_ = v___x_3640_;
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
else
{
lean_inc(v_a_3665_);
lean_dec(v___x_3640_);
v___x_3667_ = lean_box(0);
v_isShared_3668_ = v_isSharedCheck_3672_;
goto v_resetjp_3666_;
}
v_resetjp_3666_:
{
lean_object* v___x_3670_; 
if (v_isShared_3668_ == 0)
{
v___x_3670_ = v___x_3667_;
goto v_reusejp_3669_;
}
else
{
lean_object* v_reuseFailAlloc_3671_; 
v_reuseFailAlloc_3671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3671_, 0, v_a_3665_);
v___x_3670_ = v_reuseFailAlloc_3671_;
goto v_reusejp_3669_;
}
v_reusejp_3669_:
{
return v___x_3670_;
}
}
}
}
else
{
lean_object* v_a_3673_; lean_object* v___x_3675_; uint8_t v_isShared_3676_; uint8_t v_isSharedCheck_3680_; 
lean_dec_ref(v___x_3632_);
lean_dec(v___y_3622_);
lean_dec(v___y_3621_);
v_a_3673_ = lean_ctor_get(v___x_3633_, 0);
v_isSharedCheck_3680_ = !lean_is_exclusive(v___x_3633_);
if (v_isSharedCheck_3680_ == 0)
{
v___x_3675_ = v___x_3633_;
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
else
{
lean_inc(v_a_3673_);
lean_dec(v___x_3633_);
v___x_3675_ = lean_box(0);
v_isShared_3676_ = v_isSharedCheck_3680_;
goto v_resetjp_3674_;
}
v_resetjp_3674_:
{
lean_object* v___x_3678_; 
if (v_isShared_3676_ == 0)
{
v___x_3678_ = v___x_3675_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3679_; 
v_reuseFailAlloc_3679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3679_, 0, v_a_3673_);
v___x_3678_ = v_reuseFailAlloc_3679_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
return v___x_3678_;
}
}
}
}
v___jp_3681_:
{
if (!lean_is_scalar(v___y_3685_))
{
lean_object* v_val_3689_; lean_object* v___x_3690_; 
v_val_3689_ = lean_ctor_get(v___y_3685_, 0);
lean_inc(v_val_3689_);
lean_dec_ref_known(v___y_3685_, 1);
v___x_3690_ = l_Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10(v_val_3689_, v___y_3683_, v___y_3682_);
if (lean_ptr_tag(v___x_3690_) == 0)
{
lean_object* v_a_3691_; 
v_a_3691_ = lean_ctor_get(v___x_3690_, 0);
lean_inc(v_a_3691_);
lean_dec_ref_known(v___x_3690_, 1);
v___y_3618_ = v___y_3682_;
v___y_3619_ = v___y_3683_;
v___y_3620_ = v___y_3687_;
v___y_3621_ = v___y_3684_;
v___y_3622_ = v___y_3686_;
v___y_3623_ = v_a_3691_;
goto v___jp_3617_;
}
else
{
lean_object* v_a_3692_; lean_object* v___x_3694_; uint8_t v_isShared_3695_; uint8_t v_isSharedCheck_3699_; 
lean_dec(v___y_3687_);
lean_dec(v___y_3686_);
lean_dec(v___y_3684_);
v_a_3692_ = lean_ctor_get(v___x_3690_, 0);
v_isSharedCheck_3699_ = !lean_is_exclusive(v___x_3690_);
if (v_isSharedCheck_3699_ == 0)
{
v___x_3694_ = v___x_3690_;
v_isShared_3695_ = v_isSharedCheck_3699_;
goto v_resetjp_3693_;
}
else
{
lean_inc(v_a_3692_);
lean_dec(v___x_3690_);
v___x_3694_ = lean_box(0);
v_isShared_3695_ = v_isSharedCheck_3699_;
goto v_resetjp_3693_;
}
v_resetjp_3693_:
{
lean_object* v___x_3697_; 
if (v_isShared_3695_ == 0)
{
v___x_3697_ = v___x_3694_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3698_; 
v_reuseFailAlloc_3698_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3698_, 0, v_a_3692_);
v___x_3697_ = v_reuseFailAlloc_3698_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
return v___x_3697_;
}
}
}
}
else
{
lean_object* v___x_3688_; 
v___x_3688_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_3618_ = v___y_3682_;
v___y_3619_ = v___y_3683_;
v___y_3620_ = v___y_3687_;
v___y_3621_ = v___y_3684_;
v___y_3622_ = v___y_3686_;
v___y_3623_ = v___x_3688_;
goto v___jp_3617_;
}
}
v___jp_3700_:
{
lean_object* v___x_3704_; lean_object* v_tk_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3704_ = lean_unsigned_to_nat(1u);
v_tk_3705_ = l_Lean_Syntax_getArg(v_x_3464_, v___x_3704_);
v___x_3706_ = lean_unsigned_to_nat(2u);
v___x_3707_ = l_Lean_Syntax_getArg(v_x_3464_, v___x_3706_);
v___x_3708_ = lean_unsigned_to_nat(4u);
v___x_3709_ = l_Lean_Syntax_getArg(v_x_3464_, v___x_3708_);
lean_dec(v_x_3464_);
v___x_3710_ = l_Lean_Syntax_getOptional_x3f(v___x_3707_);
lean_dec(v___x_3707_);
if (!lean_is_scalar(v___x_3710_))
{
lean_object* v_val_3712_; lean_object* v___x_3714_; uint8_t v_isShared_3715_; uint8_t v_isSharedCheck_3719_; 
v_val_3712_ = lean_ctor_get(v___x_3710_, 0);
v_isSharedCheck_3719_ = !lean_is_exclusive(v___x_3710_);
if (v_isSharedCheck_3719_ == 0)
{
v___x_3714_ = v___x_3710_;
v_isShared_3715_ = v_isSharedCheck_3719_;
goto v_resetjp_3713_;
}
else
{
lean_inc(v_val_3712_);
lean_dec(v___x_3710_);
v___x_3714_ = lean_box(0);
v_isShared_3715_ = v_isSharedCheck_3719_;
goto v_resetjp_3713_;
}
v_resetjp_3713_:
{
lean_object* v___x_3717_; 
if (v_isShared_3715_ == 0)
{
v___x_3717_ = v___x_3714_;
goto v_reusejp_3716_;
}
else
{
lean_object* v_reuseFailAlloc_3718_; 
v_reuseFailAlloc_3718_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3718_, 0, v_val_3712_);
v___x_3717_ = v_reuseFailAlloc_3718_;
goto v_reusejp_3716_;
}
v_reusejp_3716_:
{
v___y_3682_ = v___y_3703_;
v___y_3683_ = v___y_3702_;
v___y_3684_ = v___x_3709_;
v___y_3685_ = v_dc_x3f_3701_;
v___y_3686_ = v_tk_3705_;
v___y_3687_ = v___x_3717_;
goto v___jp_3681_;
}
}
}
else
{
lean_object* v___x_3711_; 
v___x_3711_ = lean_box(0);
v___y_3682_ = v___y_3703_;
v___y_3683_ = v___y_3702_;
v___y_3684_ = v___x_3709_;
v___y_3685_ = v_dc_x3f_3701_;
v___y_3686_ = v_tk_3705_;
v___y_3687_ = v___x_3711_;
goto v___jp_3681_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed(lean_object* v_x_3732_, lean_object* v_a_3733_, lean_object* v_a_3734_, lean_object* v_a_3735_){
_start:
{
lean_object* v_res_3736_; 
v_res_3736_ = l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs(v_x_3732_, v_a_3733_, v_a_3734_);
lean_dec(v_a_3734_);
lean_dec_ref(v_a_3733_);
return v_res_3736_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(lean_object* v_filterFn_3737_, lean_object* v_as_3738_, lean_object* v_as_x27_3739_, lean_object* v_b_3740_, lean_object* v_a_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_){
_start:
{
lean_object* v___x_3745_; 
v___x_3745_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___redArg(v_filterFn_3737_, v_as_x27_3739_, v_b_3740_);
return v___x_3745_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0___boxed(lean_object* v_filterFn_3746_, lean_object* v_as_3747_, lean_object* v_as_x27_3748_, lean_object* v_b_3749_, lean_object* v_a_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_){
_start:
{
lean_object* v_res_3754_; 
v_res_3754_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__0(v_filterFn_3746_, v_as_3747_, v_as_x27_3748_, v_b_3749_, v_a_3750_, v___y_3751_, v___y_3752_);
lean_dec(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v_as_x27_3748_);
lean_dec(v_as_3747_);
return v_res_3754_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(lean_object* v___y_3755_, lean_object* v_x_3756_, lean_object* v_x_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
lean_object* v___x_3761_; 
v___x_3761_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___redArg(v___y_3755_, v_x_3756_, v_x_3757_);
return v___x_3761_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1___boxed(lean_object* v___y_3762_, lean_object* v_x_3763_, lean_object* v_x_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_){
_start:
{
lean_object* v_res_3768_; 
v_res_3768_ = l_List_mapM_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__1(v___y_3762_, v_x_3763_, v_x_3764_, v___y_3765_, v___y_3766_);
lean_dec(v___y_3766_);
lean_dec_ref(v___y_3765_);
lean_dec(v___y_3762_);
return v_res_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(lean_object* v_t_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_){
_start:
{
lean_object* v___x_3773_; 
v___x_3773_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___redArg(v_t_3769_, v___y_3771_);
return v___x_3773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4___boxed(lean_object* v_t_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_){
_start:
{
lean_object* v_res_3778_; 
v_res_3778_ = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__3_spec__4(v_t_3774_, v___y_3775_, v___y_3776_);
lean_dec(v___y_3776_);
lean_dec_ref(v___y_3775_);
return v_res_3778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(lean_object* v___x_3779_, lean_object* v___x_3780_, lean_object* v___x_3781_, lean_object* v_inst_3782_, lean_object* v_R_3783_, lean_object* v_a_3784_, lean_object* v_b_3785_){
_start:
{
lean_object* v___x_3786_; 
v___x_3786_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___redArg(v___x_3779_, v___x_3780_, v___x_3781_, v_a_3784_, v_b_3785_);
return v___x_3786_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6___boxed(lean_object* v___x_3787_, lean_object* v___x_3788_, lean_object* v___x_3789_, lean_object* v_inst_3790_, lean_object* v_R_3791_, lean_object* v_a_3792_, lean_object* v_b_3793_){
_start:
{
lean_object* v_res_3794_; 
v_res_3794_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6(v___x_3787_, v___x_3788_, v___x_3789_, v_inst_3790_, v_R_3791_, v_a_3792_, v_b_3793_);
lean_dec_ref(v___x_3788_);
return v_res_3794_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(lean_object* v_msgData_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_){
_start:
{
lean_object* v___x_3799_; 
v___x_3799_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___redArg(v_msgData_3795_, v___y_3797_);
return v___x_3799_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_){
_start:
{
lean_object* v_res_3804_; 
v_res_3804_ = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2_spec__5(v_msgData_3800_, v___y_3801_, v___y_3802_);
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3801_);
return v_res_3804_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(lean_object* v___x_3805_, lean_object* v___x_3806_, lean_object* v___x_3807_, lean_object* v_inst_3808_, lean_object* v_R_3809_, lean_object* v_a_3810_, lean_object* v_b_3811_){
_start:
{
lean_object* v___x_3812_; 
v___x_3812_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___redArg(v___x_3805_, v___x_3806_, v___x_3807_, v_a_3810_, v_b_3811_);
return v___x_3812_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8___boxed(lean_object* v___x_3813_, lean_object* v___x_3814_, lean_object* v___x_3815_, lean_object* v_inst_3816_, lean_object* v_R_3817_, lean_object* v_a_3818_, lean_object* v_b_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__6_spec__8(v___x_3813_, v___x_3814_, v___x_3815_, v_inst_3816_, v_R_3817_, v_a_3818_, v_b_3819_);
lean_dec_ref(v___x_3814_);
return v_res_3820_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(lean_object* v___x_3821_, lean_object* v_original_3822_, lean_object* v_a_3823_, lean_object* v_inst_3824_, lean_object* v_a_3825_){
_start:
{
lean_object* v___x_3826_; 
v___x_3826_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___redArg(v___x_3821_, v_original_3822_, v_a_3823_, v_a_3825_);
return v___x_3826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10___boxed(lean_object* v___x_3827_, lean_object* v_original_3828_, lean_object* v_a_3829_, lean_object* v_inst_3830_, lean_object* v_a_3831_){
_start:
{
lean_object* v_res_3832_; 
v_res_3832_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__10(v___x_3827_, v_original_3828_, v_a_3829_, v_inst_3830_, v_a_3831_);
lean_dec_ref(v_a_3829_);
lean_dec_ref(v_original_3828_);
lean_dec(v___x_3827_);
return v_res_3832_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(lean_object* v___x_3833_, lean_object* v_edited_3834_, lean_object* v_a_3835_, lean_object* v_inst_3836_, lean_object* v_a_3837_){
_start:
{
lean_object* v___x_3838_; 
v___x_3838_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___redArg(v___x_3833_, v_edited_3834_, v_a_3835_, v_a_3837_);
return v___x_3838_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11___boxed(lean_object* v___x_3839_, lean_object* v_edited_3840_, lean_object* v_a_3841_, lean_object* v_inst_3842_, lean_object* v_a_3843_){
_start:
{
lean_object* v_res_3844_; 
v_res_3844_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__11(v___x_3839_, v_edited_3840_, v_a_3841_, v_inst_3842_, v_a_3843_);
lean_dec_ref(v_a_3841_);
lean_dec_ref(v_edited_3840_);
lean_dec(v___x_3839_);
return v_res_3844_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(lean_object* v___x_3845_, lean_object* v_original_3846_, lean_object* v_inst_3847_, lean_object* v_a_3848_){
_start:
{
lean_object* v___x_3849_; 
v___x_3849_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___redArg(v___x_3845_, v_original_3846_, v_a_3848_);
return v___x_3849_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14___boxed(lean_object* v___x_3850_, lean_object* v_original_3851_, lean_object* v_inst_3852_, lean_object* v_a_3853_){
_start:
{
lean_object* v_res_3854_; 
v_res_3854_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__14(v___x_3850_, v_original_3851_, v_inst_3852_, v_a_3853_);
lean_dec_ref(v_original_3851_);
lean_dec(v___x_3850_);
return v_res_3854_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(lean_object* v___x_3855_, lean_object* v_edited_3856_, lean_object* v_inst_3857_, lean_object* v_a_3858_){
_start:
{
lean_object* v___x_3859_; 
v___x_3859_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___redArg(v___x_3855_, v_edited_3856_, v_a_3858_);
return v___x_3859_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15___boxed(lean_object* v___x_3860_, lean_object* v_edited_3861_, lean_object* v_inst_3862_, lean_object* v_a_3863_){
_start:
{
lean_object* v_res_3864_; 
v_res_3864_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__15(v___x_3860_, v_edited_3861_, v_inst_3862_, v_a_3863_);
lean_dec_ref(v_edited_3861_);
lean_dec(v___x_3860_);
return v_res_3864_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(lean_object* v_s_3865_, lean_object* v_inst_3866_, lean_object* v_R_3867_, lean_object* v_a_3868_, uint8_t v_b_3869_, lean_object* v_c_3870_){
_start:
{
uint8_t v___x_3871_; 
v___x_3871_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_3865_, v_a_3868_, v_b_3869_);
return v___x_3871_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___boxed(lean_object* v_s_3872_, lean_object* v_inst_3873_, lean_object* v_R_3874_, lean_object* v_a_3875_, lean_object* v_b_3876_, lean_object* v_c_3877_){
_start:
{
uint8_t v_b_boxed_3878_; uint8_t v_res_3879_; lean_object* v_r_3880_; 
v_b_boxed_3878_ = lean_unbox(v_b_3876_);
v_res_3879_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21(v_s_3872_, v_inst_3873_, v_R_3874_, v_a_3875_, v_b_boxed_3878_, v_c_3877_);
lean_dec_ref(v_s_3872_);
v_r_3880_ = lean_box(v_res_3879_);
return v_r_3880_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(lean_object* v_00_u03b1_3881_, lean_object* v_ref_3882_, lean_object* v_msg_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_){
_start:
{
lean_object* v___x_3887_; 
v___x_3887_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___redArg(v_ref_3882_, v_msg_3883_, v___y_3884_, v___y_3885_);
return v___x_3887_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23___boxed(lean_object* v_00_u03b1_3888_, lean_object* v_ref_3889_, lean_object* v_msg_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_, lean_object* v___y_3893_){
_start:
{
lean_object* v_res_3894_; 
v_res_3894_ = l_Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23(v_00_u03b1_3888_, v_ref_3889_, v_msg_3890_, v___y_3891_, v___y_3892_);
lean_dec(v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v_ref_3889_);
return v_res_3894_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(lean_object* v_as_3895_, lean_object* v_as_x27_3896_, lean_object* v_b_3897_, lean_object* v_a_3898_){
_start:
{
lean_object* v___x_3899_; 
v___x_3899_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___redArg(v_as_x27_3896_, v_b_3897_);
return v___x_3899_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16___boxed(lean_object* v_as_3900_, lean_object* v_as_x27_3901_, lean_object* v_b_3902_, lean_object* v_a_3903_){
_start:
{
lean_object* v_res_3904_; 
v_res_3904_ = l_List_forIn_x27_loop___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__16(v_as_3900_, v_as_x27_3901_, v_b_3902_, v_a_3903_);
lean_dec(v_as_x27_3901_);
lean_dec(v_as_3900_);
return v_res_3904_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(lean_object* v_lsize_3905_, lean_object* v_rsize_3906_, lean_object* v_histogram_3907_, lean_object* v_index_3908_, lean_object* v_val_3909_){
_start:
{
lean_object* v___x_3910_; 
v___x_3910_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___redArg(v_histogram_3907_, v_index_3908_, v_val_3909_);
return v___x_3910_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19___boxed(lean_object* v_lsize_3911_, lean_object* v_rsize_3912_, lean_object* v_histogram_3913_, lean_object* v_index_3914_, lean_object* v_val_3915_){
_start:
{
lean_object* v_res_3916_; 
v_res_3916_ = l_Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19(v_lsize_3911_, v_rsize_3912_, v_histogram_3913_, v_index_3914_, v_val_3915_);
lean_dec(v_rsize_3912_);
lean_dec(v_lsize_3911_);
return v_res_3916_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(lean_object* v_upperBound_3917_, lean_object* v___x_3918_, lean_object* v_fst_3919_, lean_object* v___x_3920_, lean_object* v_inst_3921_, lean_object* v_R_3922_, lean_object* v_a_3923_, lean_object* v_b_3924_, lean_object* v_c_3925_){
_start:
{
lean_object* v___x_3926_; 
v___x_3926_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___redArg(v_upperBound_3917_, v___x_3918_, v_fst_3919_, v___x_3920_, v_a_3923_, v_b_3924_);
return v___x_3926_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20___boxed(lean_object* v_upperBound_3927_, lean_object* v___x_3928_, lean_object* v_fst_3929_, lean_object* v___x_3930_, lean_object* v_inst_3931_, lean_object* v_R_3932_, lean_object* v_a_3933_, lean_object* v_b_3934_, lean_object* v_c_3935_){
_start:
{
lean_object* v_res_3936_; 
v_res_3936_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__20(v_upperBound_3927_, v___x_3928_, v_fst_3929_, v___x_3930_, v_inst_3931_, v_R_3932_, v_a_3933_, v_b_3934_, v_c_3935_);
lean_dec(v___x_3930_);
lean_dec_ref(v_fst_3929_);
lean_dec(v___x_3928_);
lean_dec(v_upperBound_3927_);
return v_res_3936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(lean_object* v_lsize_3937_, lean_object* v_rsize_3938_, lean_object* v_histogram_3939_, lean_object* v_index_3940_, lean_object* v_val_3941_){
_start:
{
lean_object* v___x_3942_; 
v___x_3942_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___redArg(v_histogram_3939_, v_index_3940_, v_val_3941_);
return v___x_3942_;
}
}
LEAN_EXPORT lean_object* l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21___boxed(lean_object* v_lsize_3943_, lean_object* v_rsize_3944_, lean_object* v_histogram_3945_, lean_object* v_index_3946_, lean_object* v_val_3947_){
_start:
{
lean_object* v_res_3948_; 
v_res_3948_ = l_Lean_Diff_Histogram_addLeft___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__21(v_lsize_3943_, v_rsize_3944_, v_histogram_3945_, v_index_3946_, v_val_3947_);
lean_dec(v_rsize_3944_);
lean_dec(v_lsize_3943_);
return v_res_3948_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(lean_object* v_upperBound_3949_, lean_object* v_fst_3950_, lean_object* v___x_3951_, lean_object* v_fst_3952_, lean_object* v_inst_3953_, lean_object* v_R_3954_, lean_object* v_a_3955_, lean_object* v_b_3956_, lean_object* v_c_3957_){
_start:
{
lean_object* v___x_3958_; 
v___x_3958_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___redArg(v_upperBound_3949_, v_fst_3950_, v___x_3951_, v_fst_3952_, v_a_3955_, v_b_3956_);
return v___x_3958_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22___boxed(lean_object* v_upperBound_3959_, lean_object* v_fst_3960_, lean_object* v___x_3961_, lean_object* v_fst_3962_, lean_object* v_inst_3963_, lean_object* v_R_3964_, lean_object* v_a_3965_, lean_object* v_b_3966_, lean_object* v_c_3967_){
_start:
{
lean_object* v_res_3968_; 
v_res_3968_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__22(v_upperBound_3959_, v_fst_3960_, v___x_3961_, v_fst_3962_, v_inst_3963_, v_R_3964_, v_a_3965_, v_b_3966_, v_c_3967_);
lean_dec_ref(v_fst_3962_);
lean_dec(v___x_3961_);
lean_dec_ref(v_fst_3960_);
lean_dec(v_upperBound_3959_);
return v_res_3968_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(lean_object* v_00_u03b1_3969_, lean_object* v_msg_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_){
_start:
{
lean_object* v___x_3974_; 
v___x_3974_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___redArg(v_msg_3970_, v___y_3971_, v___y_3972_);
return v___x_3974_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35___boxed(lean_object* v_00_u03b1_3975_, lean_object* v_msg_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_){
_start:
{
lean_object* v_res_3980_; 
v_res_3980_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35(v_00_u03b1_3975_, v_msg_3976_, v___y_3977_, v___y_3978_);
lean_dec(v___y_3978_);
lean_dec_ref(v___y_3977_);
return v_res_3980_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(lean_object* v_00_u03b2_3981_, lean_object* v_m_3982_, lean_object* v_a_3983_){
_start:
{
lean_object* v___x_3984_; 
v___x_3984_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___redArg(v_m_3982_, v_a_3983_);
return v___x_3984_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25___boxed(lean_object* v_00_u03b2_3985_, lean_object* v_m_3986_, lean_object* v_a_3987_){
_start:
{
lean_object* v_res_3988_; 
v_res_3988_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25(v_00_u03b2_3985_, v_m_3986_, v_a_3987_);
lean_dec_ref(v_a_3987_);
lean_dec_ref(v_m_3986_);
return v_res_3988_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26(lean_object* v_00_u03b2_3989_, lean_object* v_m_3990_, lean_object* v_a_3991_, lean_object* v_b_3992_){
_start:
{
lean_object* v___x_3993_; 
v___x_3993_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26___redArg(v_m_3990_, v_a_3991_, v_b_3992_);
return v___x_3993_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(lean_object* v_msgData_3994_, lean_object* v_macroStack_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_){
_start:
{
lean_object* v___x_3999_; 
v___x_3999_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___redArg(v_msgData_3994_, v_macroStack_3995_, v___y_3997_);
return v___x_3999_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40___boxed(lean_object* v_msgData_4000_, lean_object* v_macroStack_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_){
_start:
{
lean_object* v_res_4005_; 
v_res_4005_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_getDocStringText___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__10_spec__23_spec__35_spec__40(v_msgData_4000_, v_macroStack_4001_, v___y_4002_, v___y_4003_);
lean_dec(v___y_4003_);
lean_dec_ref(v___y_4002_);
return v_res_4005_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29(lean_object* v_inst_4006_, lean_object* v_R_4007_, lean_object* v_a_4008_, lean_object* v_b_4009_){
_start:
{
lean_object* v___x_4010_; 
v___x_4010_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00__private_Lean_Util_Diff_0__Lean_Diff_matchSuffix_go___at___00Lean_Diff_matchSuffix___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__15_spec__20_spec__29___redArg(v_a_4008_, v_b_4009_);
return v___x_4010_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(lean_object* v_00_u03b2_4011_, lean_object* v_a_4012_, lean_object* v_x_4013_){
_start:
{
lean_object* v___x_4014_; 
v___x_4014_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___redArg(v_a_4012_, v_x_4013_);
return v___x_4014_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35___boxed(lean_object* v_00_u03b2_4015_, lean_object* v_a_4016_, lean_object* v_x_4017_){
_start:
{
lean_object* v_res_4018_; 
v_res_4018_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__25_spec__35(v_00_u03b2_4015_, v_a_4016_, v_x_4017_);
lean_dec(v_x_4017_);
lean_dec_ref(v_a_4016_);
return v_res_4018_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(lean_object* v_00_u03b2_4019_, lean_object* v_a_4020_, lean_object* v_x_4021_){
_start:
{
uint8_t v___x_4022_; 
v___x_4022_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___redArg(v_a_4020_, v_x_4021_);
return v___x_4022_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37___boxed(lean_object* v_00_u03b2_4023_, lean_object* v_a_4024_, lean_object* v_x_4025_){
_start:
{
uint8_t v_res_4026_; lean_object* v_r_4027_; 
v_res_4026_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__37(v_00_u03b2_4023_, v_a_4024_, v_x_4025_);
lean_dec(v_x_4025_);
lean_dec_ref(v_a_4024_);
v_r_4027_ = lean_box(v_res_4026_);
return v_r_4027_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38(lean_object* v_00_u03b2_4028_, lean_object* v_data_4029_){
_start:
{
lean_object* v___x_4030_; 
v___x_4030_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38___redArg(v_data_4029_);
return v___x_4030_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39(lean_object* v_00_u03b2_4031_, lean_object* v_a_4032_, lean_object* v_b_4033_, lean_object* v_x_4034_){
_start:
{
lean_object* v___x_4035_; 
v___x_4035_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__39___redArg(v_a_4032_, v_b_4033_, v_x_4034_);
return v___x_4035_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44(lean_object* v_00_u03b2_4036_, lean_object* v_i_4037_, lean_object* v_source_4038_, lean_object* v_target_4039_){
_start:
{
lean_object* v___x_4040_; 
v___x_4040_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44___redArg(v_i_4037_, v_source_4038_, v_target_4039_);
return v___x_4040_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46(lean_object* v_00_u03b2_4041_, lean_object* v_x_4042_, lean_object* v_x_4043_){
_start:
{
lean_object* v___x_4044_; 
v___x_4044_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Diff_Histogram_addRight___at___00Lean_Diff_lcs___at___00Lean_Diff_diff___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__7_spec__12_spec__19_spec__26_spec__38_spec__44_spec__46___redArg(v_x_4042_, v_x_4043_);
return v___x_4044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1(){
_start:
{
lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4053_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4054_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___closed__1));
v___x_4055_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_4056_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___boxed), 4, 0);
v___x_4057_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4053_, v___x_4054_, v___x_4055_, v___x_4056_);
return v___x_4057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___boxed(lean_object* v_a_4058_){
_start:
{
lean_object* v_res_4059_; 
v_res_4059_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1();
return v_res_4059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3(){
_start:
{
lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v___x_4088_; 
v___x_4086_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs__1___closed__1));
v___x_4087_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___closed__6));
v___x_4088_ = l_Lean_addBuiltinDeclarationRanges(v___x_4086_, v___x_4087_);
return v___x_4088_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3___boxed(lean_object* v_a_4089_){
_start:
{
lean_object* v_res_4090_; 
v_res_4090_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_declRange__3();
return v_res_4090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(lean_object* v___y_4091_){
_start:
{
lean_object* v_doc_4093_; lean_object* v___x_4094_; 
v_doc_4093_ = lean_ctor_get(v___y_4091_, 1);
lean_inc_ref(v_doc_4093_);
v___x_4094_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4094_, 0, v_doc_4093_);
return v___x_4094_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1___boxed(lean_object* v___y_4095_, lean_object* v___y_4096_){
_start:
{
lean_object* v_res_4097_; 
v_res_4097_ = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v___y_4095_);
lean_dec_ref(v___y_4095_);
return v_res_4097_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(lean_object* v_s_4098_, lean_object* v_a_4099_, uint8_t v_b_4100_){
_start:
{
lean_object* v_str_4101_; lean_object* v_startInclusive_4102_; lean_object* v_endExclusive_4103_; lean_object* v___x_4104_; uint8_t v_decide_4105_; 
v_str_4101_ = lean_ctor_get(v_s_4098_, 0);
v_startInclusive_4102_ = lean_ctor_get(v_s_4098_, 1);
v_endExclusive_4103_ = lean_ctor_get(v_s_4098_, 2);
v___x_4104_ = lean_nat_sub(v_endExclusive_4103_, v_startInclusive_4102_);
v_decide_4105_ = lean_nat_dec_eq(v_a_4099_, v___x_4104_);
lean_dec(v___x_4104_);
if (v_decide_4105_ == 0)
{
lean_object* v___x_4106_; uint32_t v___x_4107_; uint32_t v___x_4108_; uint8_t v___x_4109_; 
v___x_4106_ = lean_nat_add(v_startInclusive_4102_, v_a_4099_);
lean_dec(v_a_4099_);
v___x_4107_ = lean_string_utf8_get_fast(v_str_4101_, v___x_4106_);
v___x_4108_ = 10;
v___x_4109_ = lean_uint32_dec_eq(v___x_4107_, v___x_4108_);
if (v___x_4109_ == 0)
{
lean_object* v___x_4110_; lean_object* v___x_4111_; 
v___x_4110_ = lean_string_utf8_next_fast(v_str_4101_, v___x_4106_);
lean_dec(v___x_4106_);
v___x_4111_ = lean_nat_sub(v___x_4110_, v_startInclusive_4102_);
v_a_4099_ = v___x_4111_;
v_b_4100_ = v___x_4109_;
goto _start;
}
else
{
lean_dec(v___x_4106_);
return v___x_4109_;
}
}
else
{
lean_dec(v_a_4099_);
return v_b_4100_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg___boxed(lean_object* v_s_4113_, lean_object* v_a_4114_, lean_object* v_b_4115_){
_start:
{
uint8_t v_b_boxed_4116_; uint8_t v_res_4117_; lean_object* v_r_4118_; 
v_b_boxed_4116_ = lean_unbox(v_b_4115_);
v_res_4117_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4113_, v_a_4114_, v_b_boxed_4116_);
lean_dec_ref(v_s_4113_);
v_r_4118_ = lean_box(v_res_4117_);
return v_r_4118_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(lean_object* v_s_4119_){
_start:
{
lean_object* v_searcher_4120_; uint8_t v___x_4121_; uint8_t v___x_4122_; 
v_searcher_4120_ = lean_unsigned_to_nat(0u);
v___x_4121_ = 0;
v___x_4122_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4119_, v_searcher_4120_, v___x_4121_);
return v___x_4122_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2___boxed(lean_object* v_s_4123_){
_start:
{
uint8_t v_res_4124_; lean_object* v_r_4125_; 
v_res_4124_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v_s_4123_);
lean_dec_ref(v_s_4123_);
v_r_4125_ = lean_box(v_res_4124_);
return v_r_4125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(lean_object* v___x_4137_, lean_object* v_fst_4138_, uint8_t v___x_4139_, lean_object* v_a_4140_, lean_object* v___x_4141_, lean_object* v___x_4142_, lean_object* v___x_4143_, lean_object* v___x_4144_, lean_object* v___x_4145_, lean_object* v___x_4146_, lean_object* v___x_4147_, lean_object* v___x_4148_, lean_object* v_snd_4149_, lean_object* v___x_4150_){
_start:
{
if (lean_obj_tag(v___x_4137_) == 1)
{
lean_object* v_val_4152_; lean_object* v___x_4154_; uint8_t v_isShared_4155_; uint8_t v_isSharedCheck_4213_; 
v_val_4152_ = lean_ctor_get(v___x_4137_, 0);
v_isSharedCheck_4213_ = !lean_is_exclusive(v___x_4137_);
if (v_isSharedCheck_4213_ == 0)
{
v___x_4154_ = v___x_4137_;
v_isShared_4155_ = v_isSharedCheck_4213_;
goto v_resetjp_4153_;
}
else
{
lean_inc(v_val_4152_);
lean_dec(v___x_4137_);
v___x_4154_ = lean_box(0);
v_isShared_4155_ = v_isSharedCheck_4213_;
goto v_resetjp_4153_;
}
v_resetjp_4153_:
{
lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; 
v___x_4156_ = lean_unsigned_to_nat(0u);
v___x_4157_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__2));
v___x_4158_ = l_Lean_Syntax_setArg(v_fst_4138_, v___x_4156_, v___x_4157_);
v___x_4159_ = l_Lean_Syntax_getPos_x3f(v___x_4158_, v___x_4139_);
lean_dec(v___x_4158_);
if (lean_obj_tag(v___x_4159_) == 1)
{
lean_object* v_val_4160_; lean_object* v___x_4162_; uint8_t v_isShared_4163_; uint8_t v_isSharedCheck_4209_; 
lean_dec_ref(v___x_4150_);
v_val_4160_ = lean_ctor_get(v___x_4159_, 0);
v_isSharedCheck_4209_ = !lean_is_exclusive(v___x_4159_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4162_ = v___x_4159_;
v_isShared_4163_ = v_isSharedCheck_4209_;
goto v_resetjp_4161_;
}
else
{
lean_inc(v_val_4160_);
lean_dec(v___x_4159_);
v___x_4162_ = lean_box(0);
v_isShared_4163_ = v_isSharedCheck_4209_;
goto v_resetjp_4161_;
}
v_resetjp_4161_:
{
lean_object* v___y_4165_; lean_object* v___x_4191_; lean_object* v___x_4197_; uint8_t v___x_4198_; 
v___x_4191_ = l_Lean_Elab_Tactic_GuardMsgs_revealTrailingWhitespace(v_snd_4149_);
v___x_4197_ = lean_string_utf8_byte_size(v___x_4191_);
v___x_4198_ = lean_nat_dec_eq(v___x_4197_, v___x_4156_);
if (v___x_4198_ == 0)
{
lean_object* v___x_4199_; lean_object* v___x_4200_; uint8_t v___x_4201_; 
v___x_4199_ = lean_string_length(v___x_4191_);
v___x_4200_ = lean_unsigned_to_nat(93u);
v___x_4201_ = lean_nat_dec_le(v___x_4199_, v___x_4200_);
if (v___x_4201_ == 0)
{
goto v___jp_4192_;
}
else
{
lean_object* v___x_4202_; uint8_t v___x_4203_; 
lean_inc_ref(v___x_4191_);
v___x_4202_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4202_, 0, v___x_4191_);
lean_ctor_set(v___x_4202_, 1, v___x_4156_);
lean_ctor_set(v___x_4202_, 2, v___x_4197_);
v___x_4203_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2(v___x_4202_);
lean_dec_ref_known(v___x_4202_, 3);
if (v___x_4203_ == 0)
{
lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___x_4207_; 
v___x_4204_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__5));
v___x_4205_ = lean_string_append(v___x_4204_, v___x_4191_);
lean_dec_ref(v___x_4191_);
v___x_4206_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__6));
v___x_4207_ = lean_string_append(v___x_4205_, v___x_4206_);
v___y_4165_ = v___x_4207_;
goto v___jp_4164_;
}
else
{
goto v___jp_4192_;
}
}
}
else
{
lean_object* v___x_4208_; 
lean_dec_ref(v___x_4191_);
v___x_4208_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_messageToString___closed__9));
v___y_4165_ = v___x_4208_;
goto v___jp_4164_;
}
v___jp_4164_:
{
lean_object* v_toEditableDocumentCore_4166_; lean_object* v_meta_4167_; lean_object* v___x_4169_; uint8_t v_isShared_4170_; uint8_t v_isSharedCheck_4187_; 
v_toEditableDocumentCore_4166_ = lean_ctor_get(v_a_4140_, 0);
lean_inc_ref(v_toEditableDocumentCore_4166_);
v_meta_4167_ = lean_ctor_get(v_toEditableDocumentCore_4166_, 0);
v_isSharedCheck_4187_ = !lean_is_exclusive(v_toEditableDocumentCore_4166_);
if (v_isSharedCheck_4187_ == 0)
{
lean_object* v_unused_4188_; lean_object* v_unused_4189_; lean_object* v_unused_4190_; 
v_unused_4188_ = lean_ctor_get(v_toEditableDocumentCore_4166_, 3);
lean_dec(v_unused_4188_);
v_unused_4189_ = lean_ctor_get(v_toEditableDocumentCore_4166_, 2);
lean_dec(v_unused_4189_);
v_unused_4190_ = lean_ctor_get(v_toEditableDocumentCore_4166_, 1);
lean_dec(v_unused_4190_);
v___x_4169_ = v_toEditableDocumentCore_4166_;
v_isShared_4170_ = v_isSharedCheck_4187_;
goto v_resetjp_4168_;
}
else
{
lean_inc(v_meta_4167_);
lean_dec(v_toEditableDocumentCore_4166_);
v___x_4169_ = lean_box(0);
v_isShared_4170_ = v_isSharedCheck_4187_;
goto v_resetjp_4168_;
}
v_resetjp_4168_:
{
lean_object* v_text_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4177_; 
v_text_4171_ = lean_ctor_get(v_meta_4167_, 3);
lean_inc_ref(v_text_4171_);
lean_dec_ref(v_meta_4167_);
v___x_4172_ = l_Lean_Server_FileWorker_EditableDocument_versionedIdentifier(v_a_4140_);
v___x_4173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4173_, 0, v_val_4152_);
lean_ctor_set(v___x_4173_, 1, v_val_4160_);
v___x_4174_ = l_Lean_FileMap_utf8RangeToLspRange(v_text_4171_, v___x_4173_);
v___x_4175_ = lean_box(0);
lean_inc(v___x_4141_);
if (v_isShared_4170_ == 0)
{
lean_ctor_set(v___x_4169_, 3, v___x_4141_);
lean_ctor_set(v___x_4169_, 2, v___x_4175_);
lean_ctor_set(v___x_4169_, 1, v___y_4165_);
lean_ctor_set(v___x_4169_, 0, v___x_4174_);
v___x_4177_ = v___x_4169_;
goto v_reusejp_4176_;
}
else
{
lean_object* v_reuseFailAlloc_4186_; 
v_reuseFailAlloc_4186_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_4186_, 0, v___x_4174_);
lean_ctor_set(v_reuseFailAlloc_4186_, 1, v___y_4165_);
lean_ctor_set(v_reuseFailAlloc_4186_, 2, v___x_4175_);
lean_ctor_set(v_reuseFailAlloc_4186_, 3, v___x_4141_);
v___x_4177_ = v_reuseFailAlloc_4186_;
goto v_reusejp_4176_;
}
v_reusejp_4176_:
{
lean_object* v___x_4178_; lean_object* v___x_4180_; 
v___x_4178_ = l_Lean_Lsp_WorkspaceEdit_ofTextEdit(v___x_4172_, v___x_4177_);
if (v_isShared_4163_ == 0)
{
lean_ctor_set(v___x_4162_, 0, v___x_4178_);
v___x_4180_ = v___x_4162_;
goto v_reusejp_4179_;
}
else
{
lean_object* v_reuseFailAlloc_4185_; 
v_reuseFailAlloc_4185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4185_, 0, v___x_4178_);
v___x_4180_ = v_reuseFailAlloc_4185_;
goto v_reusejp_4179_;
}
v_reusejp_4179_:
{
lean_object* v___x_4181_; lean_object* v___x_4183_; 
lean_inc(v___x_4141_);
v___x_4181_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4181_, 0, v___x_4141_);
lean_ctor_set(v___x_4181_, 1, v___x_4141_);
lean_ctor_set(v___x_4181_, 2, v___x_4142_);
lean_ctor_set(v___x_4181_, 3, v___x_4143_);
lean_ctor_set(v___x_4181_, 4, v___x_4144_);
lean_ctor_set(v___x_4181_, 5, v___x_4145_);
lean_ctor_set(v___x_4181_, 6, v___x_4146_);
lean_ctor_set(v___x_4181_, 7, v___x_4180_);
lean_ctor_set(v___x_4181_, 8, v___x_4147_);
lean_ctor_set(v___x_4181_, 9, v___x_4148_);
if (v_isShared_4155_ == 0)
{
lean_ctor_set_tag(v___x_4154_, 0);
lean_ctor_set(v___x_4154_, 0, v___x_4181_);
v___x_4183_ = v___x_4154_;
goto v_reusejp_4182_;
}
else
{
lean_object* v_reuseFailAlloc_4184_; 
v_reuseFailAlloc_4184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4184_, 0, v___x_4181_);
v___x_4183_ = v_reuseFailAlloc_4184_;
goto v_reusejp_4182_;
}
v_reusejp_4182_:
{
return v___x_4183_;
}
}
}
}
}
v___jp_4192_:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4193_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__3));
v___x_4194_ = lean_string_append(v___x_4193_, v___x_4191_);
lean_dec_ref(v___x_4191_);
v___x_4195_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___closed__4));
v___x_4196_ = lean_string_append(v___x_4194_, v___x_4195_);
v___y_4165_ = v___x_4196_;
goto v___jp_4164_;
}
}
}
else
{
lean_object* v___x_4211_; 
lean_dec(v___x_4159_);
lean_dec(v_val_4152_);
lean_dec_ref(v_snd_4149_);
lean_dec(v___x_4148_);
lean_dec(v___x_4147_);
lean_dec(v___x_4146_);
lean_dec(v___x_4145_);
lean_dec(v___x_4144_);
lean_dec(v___x_4143_);
lean_dec_ref(v___x_4142_);
lean_dec(v___x_4141_);
lean_dec_ref(v_a_4140_);
if (v_isShared_4155_ == 0)
{
lean_ctor_set_tag(v___x_4154_, 0);
lean_ctor_set(v___x_4154_, 0, v___x_4150_);
v___x_4211_ = v___x_4154_;
goto v_reusejp_4210_;
}
else
{
lean_object* v_reuseFailAlloc_4212_; 
v_reuseFailAlloc_4212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4212_, 0, v___x_4150_);
v___x_4211_ = v_reuseFailAlloc_4212_;
goto v_reusejp_4210_;
}
v_reusejp_4210_:
{
return v___x_4211_;
}
}
}
}
else
{
lean_object* v___x_4214_; 
lean_dec_ref(v_snd_4149_);
lean_dec(v___x_4148_);
lean_dec(v___x_4147_);
lean_dec(v___x_4146_);
lean_dec(v___x_4145_);
lean_dec(v___x_4144_);
lean_dec(v___x_4143_);
lean_dec_ref(v___x_4142_);
lean_dec(v___x_4141_);
lean_dec_ref(v_a_4140_);
lean_dec(v_fst_4138_);
lean_dec(v___x_4137_);
v___x_4214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4214_, 0, v___x_4150_);
return v___x_4214_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed(lean_object* v___x_4215_, lean_object* v_fst_4216_, lean_object* v___x_4217_, lean_object* v_a_4218_, lean_object* v___x_4219_, lean_object* v___x_4220_, lean_object* v___x_4221_, lean_object* v___x_4222_, lean_object* v___x_4223_, lean_object* v___x_4224_, lean_object* v___x_4225_, lean_object* v___x_4226_, lean_object* v_snd_4227_, lean_object* v___x_4228_, lean_object* v___y_4229_){
_start:
{
uint8_t v___x_3310__boxed_4230_; lean_object* v_res_4231_; 
v___x_3310__boxed_4230_ = lean_unbox(v___x_4217_);
v_res_4231_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0(v___x_4215_, v_fst_4216_, v___x_3310__boxed_4230_, v_a_4218_, v___x_4219_, v___x_4220_, v___x_4221_, v___x_4222_, v___x_4223_, v___x_4224_, v___x_4225_, v___x_4226_, v_snd_4227_, v___x_4228_);
return v_res_4231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(lean_object* v_as_4235_, size_t v_sz_4236_, size_t v_i_4237_, lean_object* v_b_4238_){
_start:
{
lean_object* v_a_4240_; uint8_t v___x_4244_; 
v___x_4244_ = lean_usize_dec_lt(v_i_4237_, v_sz_4236_);
if (v___x_4244_ == 0)
{
lean_inc_ref(v_b_4238_);
return v_b_4238_;
}
else
{
lean_object* v___x_4245_; lean_object* v___x_4246_; lean_object* v_a_4247_; 
v___x_4245_ = lean_box(0);
v___x_4246_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4247_ = lean_array_uget(v_as_4235_, v_i_4237_);
if (lean_obj_tag(v_a_4247_) == 1)
{
lean_object* v_i_4248_; lean_object* v___x_4250_; uint8_t v_isShared_4251_; uint8_t v_isSharedCheck_4282_; 
v_i_4248_ = lean_ctor_get(v_a_4247_, 0);
v_isSharedCheck_4282_ = !lean_is_exclusive(v_a_4247_);
if (v_isSharedCheck_4282_ == 0)
{
lean_object* v_unused_4283_; 
v_unused_4283_ = lean_ctor_get(v_a_4247_, 1);
lean_dec(v_unused_4283_);
v___x_4250_ = v_a_4247_;
v_isShared_4251_ = v_isSharedCheck_4282_;
goto v_resetjp_4249_;
}
else
{
lean_inc(v_i_4248_);
lean_dec(v_a_4247_);
v___x_4250_ = lean_box(0);
v_isShared_4251_ = v_isSharedCheck_4282_;
goto v_resetjp_4249_;
}
v_resetjp_4249_:
{
if (lean_ptr_tag(v_i_4248_) == 10)
{
lean_object* v_i_4252_; lean_object* v___x_4254_; uint8_t v_isShared_4255_; uint8_t v_isSharedCheck_4281_; 
v_i_4252_ = lean_ctor_get(v_i_4248_, 0);
v_isSharedCheck_4281_ = !lean_is_exclusive(v_i_4248_);
if (v_isSharedCheck_4281_ == 0)
{
v___x_4254_ = v_i_4248_;
v_isShared_4255_ = v_isSharedCheck_4281_;
goto v_resetjp_4253_;
}
else
{
lean_inc(v_i_4252_);
lean_dec(v_i_4248_);
v___x_4254_ = lean_box(0);
v_isShared_4255_ = v_isSharedCheck_4281_;
goto v_resetjp_4253_;
}
v_resetjp_4253_:
{
lean_object* v_stx_4256_; lean_object* v_value_4257_; lean_object* v___x_4259_; uint8_t v_isShared_4260_; uint8_t v_isSharedCheck_4280_; 
v_stx_4256_ = lean_ctor_get(v_i_4252_, 0);
v_value_4257_ = lean_ctor_get(v_i_4252_, 1);
v_isSharedCheck_4280_ = !lean_is_exclusive(v_i_4252_);
if (v_isSharedCheck_4280_ == 0)
{
v___x_4259_ = v_i_4252_;
v_isShared_4260_ = v_isSharedCheck_4280_;
goto v_resetjp_4258_;
}
else
{
lean_inc(v_value_4257_);
lean_inc(v_stx_4256_);
lean_dec(v_i_4252_);
v___x_4259_ = lean_box(0);
v_isShared_4260_ = v_isSharedCheck_4280_;
goto v_resetjp_4258_;
}
v_resetjp_4258_:
{
lean_object* v___x_4261_; lean_object* v___x_4262_; 
v___x_4261_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4262_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4257_, v___x_4261_);
lean_dec(v_value_4257_);
if (!lean_is_scalar(v___x_4262_))
{
lean_object* v_val_4263_; lean_object* v___x_4265_; uint8_t v_isShared_4266_; uint8_t v_isSharedCheck_4279_; 
v_val_4263_ = lean_ctor_get(v___x_4262_, 0);
v_isSharedCheck_4279_ = !lean_is_exclusive(v___x_4262_);
if (v_isSharedCheck_4279_ == 0)
{
v___x_4265_ = v___x_4262_;
v_isShared_4266_ = v_isSharedCheck_4279_;
goto v_resetjp_4264_;
}
else
{
lean_inc(v_val_4263_);
lean_dec(v___x_4262_);
v___x_4265_ = lean_box(0);
v_isShared_4266_ = v_isSharedCheck_4279_;
goto v_resetjp_4264_;
}
v_resetjp_4264_:
{
lean_object* v___x_4268_; 
if (v_isShared_4260_ == 0)
{
lean_ctor_set(v___x_4259_, 1, v_val_4263_);
v___x_4268_ = v___x_4259_;
goto v_reusejp_4267_;
}
else
{
lean_object* v_reuseFailAlloc_4278_; 
v_reuseFailAlloc_4278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4278_, 0, v_stx_4256_);
lean_ctor_set(v_reuseFailAlloc_4278_, 1, v_val_4263_);
v___x_4268_ = v_reuseFailAlloc_4278_;
goto v_reusejp_4267_;
}
v_reusejp_4267_:
{
lean_object* v___x_4270_; 
if (v_isShared_4266_ == 0)
{
lean_ctor_set(v___x_4265_, 0, v___x_4268_);
v___x_4270_ = v___x_4265_;
goto v_reusejp_4269_;
}
else
{
lean_object* v_reuseFailAlloc_4277_; 
v_reuseFailAlloc_4277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4277_, 0, v___x_4268_);
v___x_4270_ = v_reuseFailAlloc_4277_;
goto v_reusejp_4269_;
}
v_reusejp_4269_:
{
lean_object* v___x_4272_; 
if (v_isShared_4255_ == 0)
{
lean_ctor_set_tag(v___x_4254_, 1);
lean_ctor_set(v___x_4254_, 0, v___x_4270_);
v___x_4272_ = v___x_4254_;
goto v_reusejp_4271_;
}
else
{
lean_object* v_reuseFailAlloc_4276_; 
v_reuseFailAlloc_4276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4276_, 0, v___x_4270_);
v___x_4272_ = v_reuseFailAlloc_4276_;
goto v_reusejp_4271_;
}
v_reusejp_4271_:
{
lean_object* v___x_4274_; 
if (v_isShared_4251_ == 0)
{
lean_ctor_set_tag(v___x_4250_, 0);
lean_ctor_set(v___x_4250_, 1, v___x_4245_);
lean_ctor_set(v___x_4250_, 0, v___x_4272_);
v___x_4274_ = v___x_4250_;
goto v_reusejp_4273_;
}
else
{
lean_object* v_reuseFailAlloc_4275_; 
v_reuseFailAlloc_4275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4275_, 0, v___x_4272_);
lean_ctor_set(v_reuseFailAlloc_4275_, 1, v___x_4245_);
v___x_4274_ = v_reuseFailAlloc_4275_;
goto v_reusejp_4273_;
}
v_reusejp_4273_:
{
return v___x_4274_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4259_);
lean_dec(v_stx_4256_);
lean_del_object(v___x_4254_);
lean_del_object(v___x_4250_);
v_a_4240_ = v___x_4246_;
goto v___jp_4239_;
}
}
}
}
else
{
lean_del_object(v___x_4250_);
lean_dec_ref(v_i_4248_);
v_a_4240_ = v___x_4246_;
goto v___jp_4239_;
}
}
}
else
{
lean_dec(v_a_4247_);
v_a_4240_ = v___x_4246_;
goto v___jp_4239_;
}
}
v___jp_4239_:
{
size_t v___x_4241_; size_t v___x_4242_; 
v___x_4241_ = ((size_t)1ULL);
v___x_4242_ = lean_usize_add(v_i_4237_, v___x_4241_);
v_i_4237_ = v___x_4242_;
v_b_4238_ = v_a_4240_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___boxed(lean_object* v_as_4284_, lean_object* v_sz_4285_, lean_object* v_i_4286_, lean_object* v_b_4287_){
_start:
{
size_t v_sz_boxed_4288_; size_t v_i_boxed_4289_; lean_object* v_res_4290_; 
v_sz_boxed_4288_ = lean_unbox_usize(v_sz_4285_);
lean_dec(v_sz_4285_);
v_i_boxed_4289_ = lean_unbox_usize(v_i_4286_);
lean_dec(v_i_4286_);
v_res_4290_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4284_, v_sz_boxed_4288_, v_i_boxed_4289_, v_b_4287_);
lean_dec_ref(v_b_4287_);
lean_dec_ref(v_as_4284_);
return v_res_4290_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(lean_object* v_as_4291_, size_t v_sz_4292_, size_t v_i_4293_, lean_object* v_b_4294_){
_start:
{
lean_object* v_a_4296_; uint8_t v___x_4300_; 
v___x_4300_ = lean_usize_dec_lt(v_i_4293_, v_sz_4292_);
if (v___x_4300_ == 0)
{
lean_inc_ref(v_b_4294_);
return v_b_4294_;
}
else
{
lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v_a_4303_; 
v___x_4301_ = lean_box(0);
v___x_4302_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_a_4303_ = lean_array_uget(v_as_4291_, v_i_4293_);
if (lean_obj_tag(v_a_4303_) == 1)
{
lean_object* v_i_4304_; lean_object* v___x_4306_; uint8_t v_isShared_4307_; uint8_t v_isSharedCheck_4338_; 
v_i_4304_ = lean_ctor_get(v_a_4303_, 0);
v_isSharedCheck_4338_ = !lean_is_exclusive(v_a_4303_);
if (v_isSharedCheck_4338_ == 0)
{
lean_object* v_unused_4339_; 
v_unused_4339_ = lean_ctor_get(v_a_4303_, 1);
lean_dec(v_unused_4339_);
v___x_4306_ = v_a_4303_;
v_isShared_4307_ = v_isSharedCheck_4338_;
goto v_resetjp_4305_;
}
else
{
lean_inc(v_i_4304_);
lean_dec(v_a_4303_);
v___x_4306_ = lean_box(0);
v_isShared_4307_ = v_isSharedCheck_4338_;
goto v_resetjp_4305_;
}
v_resetjp_4305_:
{
if (lean_ptr_tag(v_i_4304_) == 10)
{
lean_object* v_i_4308_; lean_object* v___x_4310_; uint8_t v_isShared_4311_; uint8_t v_isSharedCheck_4337_; 
v_i_4308_ = lean_ctor_get(v_i_4304_, 0);
v_isSharedCheck_4337_ = !lean_is_exclusive(v_i_4304_);
if (v_isSharedCheck_4337_ == 0)
{
v___x_4310_ = v_i_4304_;
v_isShared_4311_ = v_isSharedCheck_4337_;
goto v_resetjp_4309_;
}
else
{
lean_inc(v_i_4308_);
lean_dec(v_i_4304_);
v___x_4310_ = lean_box(0);
v_isShared_4311_ = v_isSharedCheck_4337_;
goto v_resetjp_4309_;
}
v_resetjp_4309_:
{
lean_object* v_stx_4312_; lean_object* v_value_4313_; lean_object* v___x_4315_; uint8_t v_isShared_4316_; uint8_t v_isSharedCheck_4336_; 
v_stx_4312_ = lean_ctor_get(v_i_4308_, 0);
v_value_4313_ = lean_ctor_get(v_i_4308_, 1);
v_isSharedCheck_4336_ = !lean_is_exclusive(v_i_4308_);
if (v_isSharedCheck_4336_ == 0)
{
v___x_4315_ = v_i_4308_;
v_isShared_4316_ = v_isSharedCheck_4336_;
goto v_resetjp_4314_;
}
else
{
lean_inc(v_value_4313_);
lean_inc(v_stx_4312_);
lean_dec(v_i_4308_);
v___x_4315_ = lean_box(0);
v_isShared_4316_ = v_isSharedCheck_4336_;
goto v_resetjp_4314_;
}
v_resetjp_4314_:
{
lean_object* v___x_4317_; lean_object* v___x_4318_; 
v___x_4317_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_instImpl_00___x40_Lean_Elab_GuardMsgs_1707083452____hygCtx___hyg_8_));
v___x_4318_ = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl___redArg(v_value_4313_, v___x_4317_);
lean_dec(v_value_4313_);
if (!lean_is_scalar(v___x_4318_))
{
lean_object* v_val_4319_; lean_object* v___x_4321_; uint8_t v_isShared_4322_; uint8_t v_isSharedCheck_4335_; 
v_val_4319_ = lean_ctor_get(v___x_4318_, 0);
v_isSharedCheck_4335_ = !lean_is_exclusive(v___x_4318_);
if (v_isSharedCheck_4335_ == 0)
{
v___x_4321_ = v___x_4318_;
v_isShared_4322_ = v_isSharedCheck_4335_;
goto v_resetjp_4320_;
}
else
{
lean_inc(v_val_4319_);
lean_dec(v___x_4318_);
v___x_4321_ = lean_box(0);
v_isShared_4322_ = v_isSharedCheck_4335_;
goto v_resetjp_4320_;
}
v_resetjp_4320_:
{
lean_object* v___x_4324_; 
if (v_isShared_4316_ == 0)
{
lean_ctor_set(v___x_4315_, 1, v_val_4319_);
v___x_4324_ = v___x_4315_;
goto v_reusejp_4323_;
}
else
{
lean_object* v_reuseFailAlloc_4334_; 
v_reuseFailAlloc_4334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4334_, 0, v_stx_4312_);
lean_ctor_set(v_reuseFailAlloc_4334_, 1, v_val_4319_);
v___x_4324_ = v_reuseFailAlloc_4334_;
goto v_reusejp_4323_;
}
v_reusejp_4323_:
{
lean_object* v___x_4326_; 
if (v_isShared_4322_ == 0)
{
lean_ctor_set(v___x_4321_, 0, v___x_4324_);
v___x_4326_ = v___x_4321_;
goto v_reusejp_4325_;
}
else
{
lean_object* v_reuseFailAlloc_4333_; 
v_reuseFailAlloc_4333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4333_, 0, v___x_4324_);
v___x_4326_ = v_reuseFailAlloc_4333_;
goto v_reusejp_4325_;
}
v_reusejp_4325_:
{
lean_object* v___x_4328_; 
if (v_isShared_4311_ == 0)
{
lean_ctor_set_tag(v___x_4310_, 1);
lean_ctor_set(v___x_4310_, 0, v___x_4326_);
v___x_4328_ = v___x_4310_;
goto v_reusejp_4327_;
}
else
{
lean_object* v_reuseFailAlloc_4332_; 
v_reuseFailAlloc_4332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4332_, 0, v___x_4326_);
v___x_4328_ = v_reuseFailAlloc_4332_;
goto v_reusejp_4327_;
}
v_reusejp_4327_:
{
lean_object* v___x_4330_; 
if (v_isShared_4307_ == 0)
{
lean_ctor_set_tag(v___x_4306_, 0);
lean_ctor_set(v___x_4306_, 1, v___x_4301_);
lean_ctor_set(v___x_4306_, 0, v___x_4328_);
v___x_4330_ = v___x_4306_;
goto v_reusejp_4329_;
}
else
{
lean_object* v_reuseFailAlloc_4331_; 
v_reuseFailAlloc_4331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4331_, 0, v___x_4328_);
lean_ctor_set(v_reuseFailAlloc_4331_, 1, v___x_4301_);
v___x_4330_ = v_reuseFailAlloc_4331_;
goto v_reusejp_4329_;
}
v_reusejp_4329_:
{
return v___x_4330_;
}
}
}
}
}
}
else
{
lean_del_object(v___x_4315_);
lean_dec(v_stx_4312_);
lean_del_object(v___x_4310_);
lean_del_object(v___x_4306_);
v_a_4296_ = v___x_4302_;
goto v___jp_4295_;
}
}
}
}
else
{
lean_del_object(v___x_4306_);
lean_dec_ref(v_i_4304_);
v_a_4296_ = v___x_4302_;
goto v___jp_4295_;
}
}
}
else
{
lean_dec(v_a_4303_);
v_a_4296_ = v___x_4302_;
goto v___jp_4295_;
}
}
v___jp_4295_:
{
size_t v___x_4297_; size_t v___x_4298_; lean_object* v___x_4299_; 
v___x_4297_ = ((size_t)1ULL);
v___x_4298_ = lean_usize_add(v_i_4293_, v___x_4297_);
v___x_4299_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4(v_as_4291_, v_sz_4292_, v___x_4298_, v_a_4296_);
return v___x_4299_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1___boxed(lean_object* v_as_4340_, lean_object* v_sz_4341_, lean_object* v_i_4342_, lean_object* v_b_4343_){
_start:
{
size_t v_sz_boxed_4344_; size_t v_i_boxed_4345_; lean_object* v_res_4346_; 
v_sz_boxed_4344_ = lean_unbox_usize(v_sz_4341_);
lean_dec(v_sz_4341_);
v_i_boxed_4345_ = lean_unbox_usize(v_i_4342_);
lean_dec(v_i_4342_);
v_res_4346_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_as_4340_, v_sz_boxed_4344_, v_i_boxed_4345_, v_b_4343_);
lean_dec_ref(v_b_4343_);
lean_dec_ref(v_as_4340_);
return v_res_4346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(lean_object* v_x_4347_){
_start:
{
if (lean_ptr_tag(v_x_4347_) == 0)
{
lean_object* v_cs_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; size_t v_sz_4351_; size_t v___x_4352_; lean_object* v___x_4353_; lean_object* v_fst_4354_; 
v_cs_4348_ = lean_ctor_get(v_x_4347_, 0);
v___x_4349_ = lean_box(0);
v___x_4350_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4351_ = lean_array_size(v_cs_4348_);
v___x_4352_ = ((size_t)0ULL);
v___x_4353_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_cs_4348_, v_sz_4351_, v___x_4352_, v___x_4350_);
v_fst_4354_ = lean_ctor_get(v___x_4353_, 0);
lean_inc(v_fst_4354_);
lean_dec_ref(v___x_4353_);
if (!lean_is_scalar(v_fst_4354_))
{
lean_object* v_val_4355_; 
v_val_4355_ = lean_ctor_get(v_fst_4354_, 0);
lean_inc(v_val_4355_);
lean_dec_ref_known(v_fst_4354_, 1);
return v_val_4355_;
}
else
{
return v___x_4349_;
}
}
else
{
lean_object* v_vs_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; size_t v_sz_4359_; size_t v___x_4360_; lean_object* v___x_4361_; lean_object* v_fst_4362_; 
v_vs_4356_ = lean_ctor_get(v_x_4347_, 0);
v___x_4357_ = lean_box(0);
v___x_4358_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4359_ = lean_array_size(v_vs_4356_);
v___x_4360_ = ((size_t)0ULL);
v___x_4361_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_vs_4356_, v_sz_4359_, v___x_4360_, v___x_4358_);
v_fst_4362_ = lean_ctor_get(v___x_4361_, 0);
lean_inc(v_fst_4362_);
lean_dec_ref(v___x_4361_);
if (!lean_is_scalar(v_fst_4362_))
{
lean_object* v_val_4363_; 
v_val_4363_ = lean_ctor_get(v_fst_4362_, 0);
lean_inc(v_val_4363_);
lean_dec_ref_known(v_fst_4362_, 1);
return v_val_4363_;
}
else
{
return v___x_4357_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(lean_object* v_as_4364_, size_t v_sz_4365_, size_t v_i_4366_, lean_object* v_b_4367_){
_start:
{
uint8_t v___x_4368_; 
v___x_4368_ = lean_usize_dec_lt(v_i_4366_, v_sz_4365_);
if (v___x_4368_ == 0)
{
lean_inc_ref(v_b_4367_);
return v_b_4367_;
}
else
{
lean_object* v___x_4369_; lean_object* v_a_4370_; lean_object* v___x_4371_; 
v___x_4369_ = lean_box(0);
v_a_4370_ = lean_array_uget_borrowed(v_as_4364_, v_i_4366_);
v___x_4371_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_a_4370_);
if (!lean_is_scalar(v___x_4371_))
{
lean_object* v___x_4376_; lean_object* v___x_4377_; 
v___x_4376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4376_, 0, v___x_4371_);
v___x_4377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4377_, 0, v___x_4376_);
lean_ctor_set(v___x_4377_, 1, v___x_4369_);
return v___x_4377_;
}
else
{
lean_object* v___x_4372_; size_t v___x_4373_; size_t v___x_4374_; 
v___x_4372_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v___x_4373_ = ((size_t)1ULL);
v___x_4374_ = lean_usize_add(v_i_4366_, v___x_4373_);
v_i_4366_ = v___x_4374_;
v_b_4367_ = v___x_4372_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2___boxed(lean_object* v_as_4378_, lean_object* v_sz_4379_, lean_object* v_i_4380_, lean_object* v_b_4381_){
_start:
{
size_t v_sz_boxed_4382_; size_t v_i_boxed_4383_; lean_object* v_res_4384_; 
v_sz_boxed_4382_ = lean_unbox_usize(v_sz_4379_);
lean_dec(v_sz_4379_);
v_i_boxed_4383_ = lean_unbox_usize(v_i_4380_);
lean_dec(v_i_4380_);
v_res_4384_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0_spec__2(v_as_4378_, v_sz_boxed_4382_, v_i_boxed_4383_, v_b_4381_);
lean_dec_ref(v_b_4381_);
lean_dec_ref(v_as_4378_);
return v_res_4384_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0___boxed(lean_object* v_x_4385_){
_start:
{
lean_object* v_res_4386_; 
v_res_4386_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_x_4385_);
lean_dec_ref(v_x_4385_);
return v_res_4386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(lean_object* v_t_4387_){
_start:
{
lean_object* v_root_4388_; lean_object* v_tail_4389_; lean_object* v___x_4390_; 
v_root_4388_ = lean_ctor_get(v_t_4387_, 0);
v_tail_4389_ = lean_ctor_get(v_t_4387_, 1);
v___x_4390_ = l_Lean_PersistentArray_findSomeMAux___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__0(v_root_4388_);
if (!lean_is_scalar(v___x_4390_))
{
return v___x_4390_;
}
else
{
lean_object* v___x_4391_; size_t v_sz_4392_; size_t v___x_4393_; lean_object* v___x_4394_; lean_object* v_fst_4395_; 
v___x_4391_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1_spec__4___closed__0));
v_sz_4392_ = lean_array_size(v_tail_4389_);
v___x_4393_ = ((size_t)0ULL);
v___x_4394_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0_spec__1(v_tail_4389_, v_sz_4392_, v___x_4393_, v___x_4391_);
v_fst_4395_ = lean_ctor_get(v___x_4394_, 0);
lean_inc(v_fst_4395_);
lean_dec_ref(v___x_4394_);
if (!lean_is_scalar(v_fst_4395_))
{
lean_object* v_val_4396_; 
v_val_4396_ = lean_ctor_get(v_fst_4395_, 0);
lean_inc(v_val_4396_);
lean_dec_ref_known(v_fst_4395_, 1);
return v_val_4396_;
}
else
{
return v___x_4390_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0___boxed(lean_object* v_t_4397_){
_start:
{
lean_object* v_res_4398_; 
v_res_4398_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_t_4397_);
lean_dec_ref(v_t_4397_);
return v_res_4398_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(lean_object* v_node_4413_, lean_object* v_a_4414_){
_start:
{
if (lean_ptr_tag(v_node_4413_) == 1)
{
lean_object* v_children_4416_; lean_object* v_res_4417_; 
v_children_4416_ = lean_ctor_get(v_node_4413_, 1);
v_res_4417_ = l_Lean_PersistentArray_findSomeM_x3f___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__0(v_children_4416_);
if (lean_obj_tag(v_res_4417_) == 1)
{
lean_object* v_val_4418_; lean_object* v___x_4420_; uint8_t v_isShared_4421_; uint8_t v_isSharedCheck_4455_; 
v_val_4418_ = lean_ctor_get(v_res_4417_, 0);
v_isSharedCheck_4455_ = !lean_is_exclusive(v_res_4417_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4420_ = v_res_4417_;
v_isShared_4421_ = v_isSharedCheck_4455_;
goto v_resetjp_4419_;
}
else
{
lean_inc(v_val_4418_);
lean_dec(v_res_4417_);
v___x_4420_ = lean_box(0);
v_isShared_4421_ = v_isSharedCheck_4455_;
goto v_resetjp_4419_;
}
v_resetjp_4419_:
{
lean_object* v_fst_4422_; lean_object* v_snd_4423_; lean_object* v___x_4425_; uint8_t v_isShared_4426_; uint8_t v_isSharedCheck_4454_; 
v_fst_4422_ = lean_ctor_get(v_val_4418_, 0);
v_snd_4423_ = lean_ctor_get(v_val_4418_, 1);
v_isSharedCheck_4454_ = !lean_is_exclusive(v_val_4418_);
if (v_isSharedCheck_4454_ == 0)
{
v___x_4425_ = v_val_4418_;
v_isShared_4426_ = v_isSharedCheck_4454_;
goto v_resetjp_4424_;
}
else
{
lean_inc(v_snd_4423_);
lean_inc(v_fst_4422_);
lean_dec(v_val_4418_);
v___x_4425_ = lean_box(0);
v_isShared_4426_ = v_isSharedCheck_4454_;
goto v_resetjp_4424_;
}
v_resetjp_4424_:
{
lean_object* v___x_4427_; lean_object* v_a_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4453_; 
v___x_4427_ = l_Lean_Server_RequestM_readDoc___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__1(v_a_4414_);
v_a_4428_ = lean_ctor_get(v___x_4427_, 0);
v_isSharedCheck_4453_ = !lean_is_exclusive(v___x_4427_);
if (v_isSharedCheck_4453_ == 0)
{
v___x_4430_ = v___x_4427_;
v_isShared_4431_ = v_isSharedCheck_4453_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_a_4428_);
lean_dec(v___x_4427_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4453_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; uint8_t v___x_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; lean_object* v___x_4438_; lean_object* v___x_4439_; lean_object* v___y_4440_; lean_object* v___x_4442_; 
v___x_4432_ = lean_box(0);
v___x_4433_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__0));
v___x_4434_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__2));
v___x_4435_ = 1;
v___x_4436_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__3));
v___x_4437_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__4));
v___x_4438_ = l_Lean_Syntax_getPos_x3f(v_fst_4422_, v___x_4435_);
v___x_4439_ = lean_box(v___x_4435_);
v___y_4440_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___lam__0___boxed), 15, 14);
lean_closure_set(v___y_4440_, 0, v___x_4438_);
lean_closure_set(v___y_4440_, 1, v_fst_4422_);
lean_closure_set(v___y_4440_, 2, v___x_4439_);
lean_closure_set(v___y_4440_, 3, v_a_4428_);
lean_closure_set(v___y_4440_, 4, v___x_4432_);
lean_closure_set(v___y_4440_, 5, v___x_4433_);
lean_closure_set(v___y_4440_, 6, v___x_4434_);
lean_closure_set(v___y_4440_, 7, v___x_4432_);
lean_closure_set(v___y_4440_, 8, v___x_4436_);
lean_closure_set(v___y_4440_, 9, v___x_4432_);
lean_closure_set(v___y_4440_, 10, v___x_4432_);
lean_closure_set(v___y_4440_, 11, v___x_4432_);
lean_closure_set(v___y_4440_, 12, v_snd_4423_);
lean_closure_set(v___y_4440_, 13, v___x_4437_);
if (v_isShared_4421_ == 0)
{
lean_ctor_set(v___x_4420_, 0, v___y_4440_);
v___x_4442_ = v___x_4420_;
goto v_reusejp_4441_;
}
else
{
lean_object* v_reuseFailAlloc_4452_; 
v_reuseFailAlloc_4452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4452_, 0, v___y_4440_);
v___x_4442_ = v_reuseFailAlloc_4452_;
goto v_reusejp_4441_;
}
v_reusejp_4441_:
{
lean_object* v___x_4444_; 
if (v_isShared_4426_ == 0)
{
lean_ctor_set(v___x_4425_, 1, v___x_4442_);
lean_ctor_set(v___x_4425_, 0, v___x_4437_);
v___x_4444_ = v___x_4425_;
goto v_reusejp_4443_;
}
else
{
lean_object* v_reuseFailAlloc_4451_; 
v_reuseFailAlloc_4451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4451_, 0, v___x_4437_);
lean_ctor_set(v_reuseFailAlloc_4451_, 1, v___x_4442_);
v___x_4444_ = v_reuseFailAlloc_4451_;
goto v_reusejp_4443_;
}
v_reusejp_4443_:
{
lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4449_; 
v___x_4445_ = lean_unsigned_to_nat(1u);
v___x_4446_ = lean_mk_empty_array_with_capacity(v___x_4445_);
v___x_4447_ = lean_array_push(v___x_4446_, v___x_4444_);
if (v_isShared_4431_ == 0)
{
lean_ctor_set(v___x_4430_, 0, v___x_4447_);
v___x_4449_ = v___x_4430_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v___x_4447_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
return v___x_4449_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_4456_; lean_object* v___x_4457_; 
lean_dec(v_res_4417_);
v___x_4456_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v___x_4457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4457_, 0, v___x_4456_);
return v___x_4457_;
}
}
else
{
lean_object* v___x_4458_; lean_object* v___x_4459_; 
v___x_4458_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___closed__5));
v___x_4459_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4459_, 0, v___x_4458_);
return v___x_4459_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg___boxed(lean_object* v_node_4460_, lean_object* v_a_4461_, lean_object* v_a_4462_){
_start:
{
lean_object* v_res_4463_; 
v_res_4463_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4460_, v_a_4461_);
lean_dec_ref(v_a_4461_);
lean_dec_ref(v_node_4460_);
return v_res_4463_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(lean_object* v_x_4464_, lean_object* v_x_4465_, lean_object* v_x_4466_, lean_object* v_node_4467_, lean_object* v_a_4468_){
_start:
{
lean_object* v___x_4470_; 
v___x_4470_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___redArg(v_node_4467_, v_a_4468_);
return v___x_4470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed(lean_object* v_x_4471_, lean_object* v_x_4472_, lean_object* v_x_4473_, lean_object* v_node_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_){
_start:
{
lean_object* v_res_4477_; 
v_res_4477_ = l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction(v_x_4471_, v_x_4472_, v_x_4473_, v_node_4474_, v_a_4475_);
lean_dec_ref(v_a_4475_);
lean_dec_ref(v_node_4474_);
lean_dec_ref(v_x_4473_);
lean_dec_ref(v_x_4472_);
lean_dec_ref(v_x_4471_);
return v_res_4477_;
}
}
LEAN_EXPORT uint8_t l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(lean_object* v_s_4478_, lean_object* v_inst_4479_, lean_object* v_R_4480_, lean_object* v_a_4481_, uint8_t v_b_4482_, lean_object* v_c_4483_){
_start:
{
uint8_t v___x_4484_; 
v___x_4484_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___redArg(v_s_4478_, v_a_4481_, v_b_4482_);
return v___x_4484_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4___boxed(lean_object* v_s_4485_, lean_object* v_inst_4486_, lean_object* v_R_4487_, lean_object* v_a_4488_, lean_object* v_b_4489_, lean_object* v_c_4490_){
_start:
{
uint8_t v_b_boxed_4491_; uint8_t v_res_4492_; lean_object* v_r_4493_; 
v_b_boxed_4491_ = lean_unbox(v_b_4489_);
v_res_4492_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_spec__2_spec__4(v_s_4485_, v_inst_4486_, v_R_4487_, v_a_4488_, v_b_boxed_4491_, v_c_4490_);
lean_dec_ref(v_s_4485_);
v_r_4493_ = lean_box(v_res_4492_);
return v_r_4493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_(){
_start:
{
lean_object* v___x_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4499_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1___closed__0_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_));
v___x_4500_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___boxed), 6, 0);
v___x_4501_ = l_Lean_CodeAction_insertBuiltin(v___x_4499_, v___x_4500_);
return v___x_4501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354____boxed(lean_object* v_a_4502_){
_start:
{
lean_object* v_res_4503_; 
v_res_4503_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction___regBuiltin_Lean_Elab_Tactic_GuardMsgs_guardMsgsCodeAction_declare__1_00___x40_Lean_Elab_GuardMsgs_1904941021____hygCtx___hyg_354_();
return v_res_4503_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2(void){
_start:
{
lean_object* v___x_4509_; lean_object* v___x_4510_; 
v___x_4509_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4510_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v___x_4509_);
return v___x_4510_;
}
}
static lean_object* _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3(void){
_start:
{
lean_object* v___x_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; 
v___x_4511_ = lean_unsigned_to_nat(0u);
v___x_4512_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__2);
v___x_4513_ = ((lean_object*)(l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__1));
v___x_4514_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4513_);
lean_ctor_set(v___x_4514_, 1, v___x_4512_);
lean_ctor_set(v___x_4514_, 2, v___x_4511_);
lean_ctor_set(v___x_4514_, 3, v___x_4511_);
return v___x_4514_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(lean_object* v_s_4515_){
_start:
{
lean_object* v___x_4516_; uint8_t v___x_4517_; uint8_t v___x_4518_; 
v___x_4516_ = lean_obj_once(&l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3, &l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3_once, _init_l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___closed__3);
v___x_4517_ = 0;
v___x_4518_ = l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__9_spec__21___redArg(v_s_4515_, v___x_4516_, v___x_4517_);
return v___x_4518_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0___boxed(lean_object* v_s_4519_){
_start:
{
uint8_t v_res_4520_; lean_object* v_r_4521_; 
v_res_4520_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v_s_4519_);
lean_dec_ref(v_s_4519_);
v_r_4521_ = lean_box(v_res_4520_);
return v_r_4521_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(uint8_t v_foundPanic_4522_, lean_object* v_as_x27_4523_, uint8_t v_b_4524_){
_start:
{
if (!lean_is_scalar(v_as_x27_4523_))
{
lean_object* v_head_4528_; uint8_t v_isSilent_4529_; 
v_head_4528_ = lean_ctor_get(v_as_x27_4523_, 0);
v_isSilent_4529_ = lean_ctor_get_uint8(v_head_4528_, sizeof(void*)*5 + 2);
if (v_isSilent_4529_ == 0)
{
lean_object* v_tail_4530_; lean_object* v_data_4531_; lean_object* v___x_4532_; lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; uint8_t v___x_4536_; 
v_tail_4530_ = lean_ctor_get(v_as_x27_4523_, 1);
v_data_4531_ = lean_ctor_get(v_head_4528_, 4);
lean_inc(v_data_4531_);
v___x_4532_ = l_Lean_MessageData_toString(v_data_4531_);
v___x_4533_ = lean_unsigned_to_nat(0u);
v___x_4534_ = lean_string_utf8_byte_size(v___x_4532_);
v___x_4535_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_4535_, 0, v___x_4532_);
lean_ctor_set(v___x_4535_, 1, v___x_4533_);
lean_ctor_set(v___x_4535_, 2, v___x_4534_);
v___x_4536_ = l_String_Slice_contains___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__0(v___x_4535_);
lean_dec_ref_known(v___x_4535_, 3);
if (v___x_4536_ == 0)
{
v_as_x27_4523_ = v_tail_4530_;
goto _start;
}
else
{
lean_object* v___x_4538_; lean_object* v___x_4539_; 
v___x_4538_ = lean_box(v_foundPanic_4522_);
v___x_4539_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4539_, 0, v___x_4538_);
return v___x_4539_;
}
}
else
{
lean_object* v_tail_4540_; 
v_tail_4540_ = lean_ctor_get(v_as_x27_4523_, 1);
v_as_x27_4523_ = v_tail_4540_;
goto _start;
}
}
else
{
lean_object* v___x_4526_; lean_object* v___x_4527_; 
v___x_4526_ = lean_box(v_b_4524_);
v___x_4527_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4527_, 0, v___x_4526_);
return v___x_4527_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg___boxed(lean_object* v_foundPanic_4542_, lean_object* v_as_x27_4543_, lean_object* v_b_4544_, lean_object* v___y_4545_){
_start:
{
uint8_t v_foundPanic_boxed_4546_; uint8_t v_b_boxed_4547_; lean_object* v_res_4548_; 
v_foundPanic_boxed_4546_ = lean_unbox(v_foundPanic_4542_);
v_b_boxed_4547_ = lean_unbox(v_b_4544_);
v_res_4548_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_boxed_4546_, v_as_x27_4543_, v_b_boxed_4547_);
lean_dec(v_as_x27_4543_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(lean_object* v_msgData_4549_, uint8_t v_severity_4550_, uint8_t v_isSilent_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_){
_start:
{
lean_object* v___x_4555_; 
v___x_4555_ = l_Lean_Elab_Command_getRef___redArg(v___y_4552_);
if (lean_ptr_tag(v___x_4555_) == 0)
{
lean_object* v_a_4556_; lean_object* v___x_4557_; 
v_a_4556_ = lean_ctor_get(v___x_4555_, 0);
lean_inc(v_a_4556_);
lean_dec_ref_known(v___x_4555_, 1);
v___x_4557_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardMsgs_spec__2_spec__2(v_a_4556_, v_msgData_4549_, v_severity_4550_, v_isSilent_4551_, v___y_4552_, v___y_4553_);
lean_dec(v_a_4556_);
return v___x_4557_;
}
else
{
lean_object* v_a_4558_; lean_object* v___x_4560_; uint8_t v_isShared_4561_; uint8_t v_isSharedCheck_4565_; 
lean_dec_ref(v_msgData_4549_);
v_a_4558_ = lean_ctor_get(v___x_4555_, 0);
v_isSharedCheck_4565_ = !lean_is_exclusive(v___x_4555_);
if (v_isSharedCheck_4565_ == 0)
{
v___x_4560_ = v___x_4555_;
v_isShared_4561_ = v_isSharedCheck_4565_;
goto v_resetjp_4559_;
}
else
{
lean_inc(v_a_4558_);
lean_dec(v___x_4555_);
v___x_4560_ = lean_box(0);
v_isShared_4561_ = v_isSharedCheck_4565_;
goto v_resetjp_4559_;
}
v_resetjp_4559_:
{
lean_object* v___x_4563_; 
if (v_isShared_4561_ == 0)
{
v___x_4563_ = v___x_4560_;
goto v_reusejp_4562_;
}
else
{
lean_object* v_reuseFailAlloc_4564_; 
v_reuseFailAlloc_4564_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4564_, 0, v_a_4558_);
v___x_4563_ = v_reuseFailAlloc_4564_;
goto v_reusejp_4562_;
}
v_reusejp_4562_:
{
return v___x_4563_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2___boxed(lean_object* v_msgData_4566_, lean_object* v_severity_4567_, lean_object* v_isSilent_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
uint8_t v_severity_boxed_4572_; uint8_t v_isSilent_boxed_4573_; lean_object* v_res_4574_; 
v_severity_boxed_4572_ = lean_unbox(v_severity_4567_);
v_isSilent_boxed_4573_ = lean_unbox(v_isSilent_4568_);
v_res_4574_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4566_, v_severity_boxed_4572_, v_isSilent_boxed_4573_, v___y_4569_, v___y_4570_);
lean_dec(v___y_4570_);
lean_dec_ref(v___y_4569_);
return v_res_4574_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(lean_object* v_msgData_4575_, lean_object* v___y_4576_, lean_object* v___y_4577_){
_start:
{
uint8_t v___x_4579_; uint8_t v___x_4580_; lean_object* v___x_4581_; 
v___x_4579_ = 2;
v___x_4580_ = 0;
v___x_4581_ = l_Lean_log___at___00Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2_spec__2(v_msgData_4575_, v___x_4579_, v___x_4580_, v___y_4576_, v___y_4577_);
return v___x_4581_;
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2___boxed(lean_object* v_msgData_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_){
_start:
{
lean_object* v_res_4586_; 
v_res_4586_ = l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v_msgData_4582_, v___y_4583_, v___y_4584_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
return v_res_4586_;
}
}
static lean_object* _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4(void){
_start:
{
lean_object* v___x_4594_; lean_object* v___x_4595_; 
v___x_4594_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__3));
v___x_4595_ = l_Lean_MessageData_ofFormat(v___x_4594_);
return v___x_4595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(lean_object* v_x_4596_, lean_object* v_a_4597_, lean_object* v_a_4598_){
_start:
{
lean_object* v___x_4600_; uint8_t v_foundPanic_4601_; 
v___x_4600_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
lean_inc(v_x_4596_);
v_foundPanic_4601_ = l_Lean_Syntax_isOfKind(v_x_4596_, v___x_4600_);
if (v_foundPanic_4601_ == 0)
{
lean_object* v___x_4602_; 
lean_dec(v_x_4596_);
v___x_4602_ = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Tactic_GuardMsgs_parseGuardMsgsFilterAction_spec__0___redArg();
return v___x_4602_;
}
else
{
lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4605_; 
v___x_4603_ = lean_unsigned_to_nat(2u);
v___x_4604_ = l_Lean_Syntax_getArg(v_x_4596_, v___x_4603_);
lean_dec(v_x_4596_);
v___x_4605_ = l_Lean_Elab_Tactic_GuardMsgs_runAndCollectMessages(v___x_4604_, v_a_4597_, v_a_4598_);
if (lean_ptr_tag(v___x_4605_) == 0)
{
lean_object* v_a_4606_; uint8_t v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v_a_4610_; lean_object* v___x_4612_; uint8_t v_isShared_4613_; uint8_t v_isSharedCheck_4666_; 
v_a_4606_ = lean_ctor_get(v___x_4605_, 0);
lean_inc(v_a_4606_);
lean_dec_ref_known(v___x_4605_, 1);
v___x_4607_ = 0;
v___x_4608_ = l_Lean_MessageLog_toList(v_a_4606_);
v___x_4609_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4601_, v___x_4608_, v___x_4607_);
lean_dec(v___x_4608_);
v_a_4610_ = lean_ctor_get(v___x_4609_, 0);
v_isSharedCheck_4666_ = !lean_is_exclusive(v___x_4609_);
if (v_isSharedCheck_4666_ == 0)
{
v___x_4612_ = v___x_4609_;
v_isShared_4613_ = v_isSharedCheck_4666_;
goto v_resetjp_4611_;
}
else
{
lean_inc(v_a_4610_);
lean_dec(v___x_4609_);
v___x_4612_ = lean_box(0);
v_isShared_4613_ = v_isSharedCheck_4666_;
goto v_resetjp_4611_;
}
v_resetjp_4611_:
{
uint8_t v___x_4614_; 
v___x_4614_ = lean_unbox(v_a_4610_);
lean_dec(v_a_4610_);
if (v___x_4614_ == 0)
{
lean_object* v___x_4615_; lean_object* v_env_4616_; lean_object* v_scopes_4617_; lean_object* v_usedQuotCtxts_4618_; lean_object* v_nextMacroScope_4619_; lean_object* v_maxRecDepth_4620_; lean_object* v_ngen_4621_; lean_object* v_auxDeclNGen_4622_; lean_object* v_infoState_4623_; lean_object* v_traceState_4624_; lean_object* v_snapshotTasks_4625_; lean_object* v_prevLinterStates_4626_; lean_object* v_codeQualityEntryTasks_4627_; lean_object* v___x_4629_; uint8_t v_isShared_4630_; uint8_t v_isSharedCheck_4637_; 
lean_del_object(v___x_4612_);
v___x_4615_ = lean_st_ref_take(v_a_4598_);
v_env_4616_ = lean_ctor_get(v___x_4615_, 0);
v_scopes_4617_ = lean_ctor_get(v___x_4615_, 2);
v_usedQuotCtxts_4618_ = lean_ctor_get(v___x_4615_, 3);
v_nextMacroScope_4619_ = lean_ctor_get(v___x_4615_, 4);
v_maxRecDepth_4620_ = lean_ctor_get(v___x_4615_, 5);
v_ngen_4621_ = lean_ctor_get(v___x_4615_, 6);
v_auxDeclNGen_4622_ = lean_ctor_get(v___x_4615_, 7);
v_infoState_4623_ = lean_ctor_get(v___x_4615_, 8);
v_traceState_4624_ = lean_ctor_get(v___x_4615_, 9);
v_snapshotTasks_4625_ = lean_ctor_get(v___x_4615_, 10);
v_prevLinterStates_4626_ = lean_ctor_get(v___x_4615_, 11);
v_codeQualityEntryTasks_4627_ = lean_ctor_get(v___x_4615_, 12);
v_isSharedCheck_4637_ = !lean_is_exclusive(v___x_4615_);
if (v_isSharedCheck_4637_ == 0)
{
lean_object* v_unused_4638_; 
v_unused_4638_ = lean_ctor_get(v___x_4615_, 1);
lean_dec(v_unused_4638_);
v___x_4629_ = v___x_4615_;
v_isShared_4630_ = v_isSharedCheck_4637_;
goto v_resetjp_4628_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4627_);
lean_inc(v_prevLinterStates_4626_);
lean_inc(v_snapshotTasks_4625_);
lean_inc(v_traceState_4624_);
lean_inc(v_infoState_4623_);
lean_inc(v_auxDeclNGen_4622_);
lean_inc(v_ngen_4621_);
lean_inc(v_maxRecDepth_4620_);
lean_inc(v_nextMacroScope_4619_);
lean_inc(v_usedQuotCtxts_4618_);
lean_inc(v_scopes_4617_);
lean_inc(v_env_4616_);
lean_dec(v___x_4615_);
v___x_4629_ = lean_box(0);
v_isShared_4630_ = v_isSharedCheck_4637_;
goto v_resetjp_4628_;
}
v_resetjp_4628_:
{
lean_object* v___x_4632_; 
if (v_isShared_4630_ == 0)
{
lean_ctor_set(v___x_4629_, 1, v_a_4606_);
v___x_4632_ = v___x_4629_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v_env_4616_);
lean_ctor_set(v_reuseFailAlloc_4636_, 1, v_a_4606_);
lean_ctor_set(v_reuseFailAlloc_4636_, 2, v_scopes_4617_);
lean_ctor_set(v_reuseFailAlloc_4636_, 3, v_usedQuotCtxts_4618_);
lean_ctor_set(v_reuseFailAlloc_4636_, 4, v_nextMacroScope_4619_);
lean_ctor_set(v_reuseFailAlloc_4636_, 5, v_maxRecDepth_4620_);
lean_ctor_set(v_reuseFailAlloc_4636_, 6, v_ngen_4621_);
lean_ctor_set(v_reuseFailAlloc_4636_, 7, v_auxDeclNGen_4622_);
lean_ctor_set(v_reuseFailAlloc_4636_, 8, v_infoState_4623_);
lean_ctor_set(v_reuseFailAlloc_4636_, 9, v_traceState_4624_);
lean_ctor_set(v_reuseFailAlloc_4636_, 10, v_snapshotTasks_4625_);
lean_ctor_set(v_reuseFailAlloc_4636_, 11, v_prevLinterStates_4626_);
lean_ctor_set(v_reuseFailAlloc_4636_, 12, v_codeQualityEntryTasks_4627_);
v___x_4632_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
lean_object* v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; 
v___x_4633_ = lean_st_ref_put(v_a_4598_, v___x_4632_);
v___x_4634_ = lean_obj_once(&l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4, &l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4_once, _init_l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__4);
v___x_4635_ = l_Lean_logError___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__2(v___x_4634_, v_a_4597_, v_a_4598_);
return v___x_4635_;
}
}
}
else
{
lean_object* v___x_4639_; lean_object* v_env_4640_; lean_object* v_scopes_4641_; lean_object* v_usedQuotCtxts_4642_; lean_object* v_nextMacroScope_4643_; lean_object* v_maxRecDepth_4644_; lean_object* v_ngen_4645_; lean_object* v_auxDeclNGen_4646_; lean_object* v_infoState_4647_; lean_object* v_traceState_4648_; lean_object* v_snapshotTasks_4649_; lean_object* v_prevLinterStates_4650_; lean_object* v_codeQualityEntryTasks_4651_; lean_object* v___x_4653_; uint8_t v_isShared_4654_; uint8_t v_isSharedCheck_4664_; 
lean_dec(v_a_4606_);
v___x_4639_ = lean_st_ref_take(v_a_4598_);
v_env_4640_ = lean_ctor_get(v___x_4639_, 0);
v_scopes_4641_ = lean_ctor_get(v___x_4639_, 2);
v_usedQuotCtxts_4642_ = lean_ctor_get(v___x_4639_, 3);
v_nextMacroScope_4643_ = lean_ctor_get(v___x_4639_, 4);
v_maxRecDepth_4644_ = lean_ctor_get(v___x_4639_, 5);
v_ngen_4645_ = lean_ctor_get(v___x_4639_, 6);
v_auxDeclNGen_4646_ = lean_ctor_get(v___x_4639_, 7);
v_infoState_4647_ = lean_ctor_get(v___x_4639_, 8);
v_traceState_4648_ = lean_ctor_get(v___x_4639_, 9);
v_snapshotTasks_4649_ = lean_ctor_get(v___x_4639_, 10);
v_prevLinterStates_4650_ = lean_ctor_get(v___x_4639_, 11);
v_codeQualityEntryTasks_4651_ = lean_ctor_get(v___x_4639_, 12);
v_isSharedCheck_4664_ = !lean_is_exclusive(v___x_4639_);
if (v_isSharedCheck_4664_ == 0)
{
lean_object* v_unused_4665_; 
v_unused_4665_ = lean_ctor_get(v___x_4639_, 1);
lean_dec(v_unused_4665_);
v___x_4653_ = v___x_4639_;
v_isShared_4654_ = v_isSharedCheck_4664_;
goto v_resetjp_4652_;
}
else
{
lean_inc(v_codeQualityEntryTasks_4651_);
lean_inc(v_prevLinterStates_4650_);
lean_inc(v_snapshotTasks_4649_);
lean_inc(v_traceState_4648_);
lean_inc(v_infoState_4647_);
lean_inc(v_auxDeclNGen_4646_);
lean_inc(v_ngen_4645_);
lean_inc(v_maxRecDepth_4644_);
lean_inc(v_nextMacroScope_4643_);
lean_inc(v_usedQuotCtxts_4642_);
lean_inc(v_scopes_4641_);
lean_inc(v_env_4640_);
lean_dec(v___x_4639_);
v___x_4653_ = lean_box(0);
v_isShared_4654_ = v_isSharedCheck_4664_;
goto v_resetjp_4652_;
}
v_resetjp_4652_:
{
lean_object* v___x_4655_; lean_object* v___x_4656_; lean_object* v___x_4658_; 
v___x_4655_ = lean_box(0);
v___x_4656_ = l_Lean_MessageLog_empty;
if (v_isShared_4654_ == 0)
{
lean_ctor_set(v___x_4653_, 1, v___x_4656_);
v___x_4658_ = v___x_4653_;
goto v_reusejp_4657_;
}
else
{
lean_object* v_reuseFailAlloc_4663_; 
v_reuseFailAlloc_4663_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_4663_, 0, v_env_4640_);
lean_ctor_set(v_reuseFailAlloc_4663_, 1, v___x_4656_);
lean_ctor_set(v_reuseFailAlloc_4663_, 2, v_scopes_4641_);
lean_ctor_set(v_reuseFailAlloc_4663_, 3, v_usedQuotCtxts_4642_);
lean_ctor_set(v_reuseFailAlloc_4663_, 4, v_nextMacroScope_4643_);
lean_ctor_set(v_reuseFailAlloc_4663_, 5, v_maxRecDepth_4644_);
lean_ctor_set(v_reuseFailAlloc_4663_, 6, v_ngen_4645_);
lean_ctor_set(v_reuseFailAlloc_4663_, 7, v_auxDeclNGen_4646_);
lean_ctor_set(v_reuseFailAlloc_4663_, 8, v_infoState_4647_);
lean_ctor_set(v_reuseFailAlloc_4663_, 9, v_traceState_4648_);
lean_ctor_set(v_reuseFailAlloc_4663_, 10, v_snapshotTasks_4649_);
lean_ctor_set(v_reuseFailAlloc_4663_, 11, v_prevLinterStates_4650_);
lean_ctor_set(v_reuseFailAlloc_4663_, 12, v_codeQualityEntryTasks_4651_);
v___x_4658_ = v_reuseFailAlloc_4663_;
goto v_reusejp_4657_;
}
v_reusejp_4657_:
{
lean_object* v___x_4659_; lean_object* v___x_4661_; 
v___x_4659_ = lean_st_ref_put(v_a_4598_, v___x_4658_);
if (v_isShared_4613_ == 0)
{
lean_ctor_set(v___x_4612_, 0, v___x_4655_);
v___x_4661_ = v___x_4612_;
goto v_reusejp_4660_;
}
else
{
lean_object* v_reuseFailAlloc_4662_; 
v_reuseFailAlloc_4662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4662_, 0, v___x_4655_);
v___x_4661_ = v_reuseFailAlloc_4662_;
goto v_reusejp_4660_;
}
v_reusejp_4660_:
{
return v___x_4661_;
}
}
}
}
}
}
else
{
lean_object* v_a_4667_; lean_object* v___x_4669_; uint8_t v_isShared_4670_; uint8_t v_isSharedCheck_4674_; 
v_a_4667_ = lean_ctor_get(v___x_4605_, 0);
v_isSharedCheck_4674_ = !lean_is_exclusive(v___x_4605_);
if (v_isSharedCheck_4674_ == 0)
{
v___x_4669_ = v___x_4605_;
v_isShared_4670_ = v_isSharedCheck_4674_;
goto v_resetjp_4668_;
}
else
{
lean_inc(v_a_4667_);
lean_dec(v___x_4605_);
v___x_4669_ = lean_box(0);
v_isShared_4670_ = v_isSharedCheck_4674_;
goto v_resetjp_4668_;
}
v_resetjp_4668_:
{
lean_object* v___x_4672_; 
if (v_isShared_4670_ == 0)
{
v___x_4672_ = v___x_4669_;
goto v_reusejp_4671_;
}
else
{
lean_object* v_reuseFailAlloc_4673_; 
v_reuseFailAlloc_4673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4673_, 0, v_a_4667_);
v___x_4672_ = v_reuseFailAlloc_4673_;
goto v_reusejp_4671_;
}
v_reusejp_4671_:
{
return v___x_4672_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed(lean_object* v_x_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_){
_start:
{
lean_object* v_res_4679_; 
v_res_4679_ = l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic(v_x_4675_, v_a_4676_, v_a_4677_);
lean_dec(v_a_4677_);
lean_dec_ref(v_a_4676_);
return v_res_4679_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(uint8_t v_foundPanic_4680_, lean_object* v_as_4681_, lean_object* v_as_x27_4682_, uint8_t v_b_4683_, lean_object* v_a_4684_, lean_object* v___y_4685_, lean_object* v___y_4686_){
_start:
{
lean_object* v___x_4688_; 
v___x_4688_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___redArg(v_foundPanic_4680_, v_as_x27_4682_, v_b_4683_);
return v___x_4688_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1___boxed(lean_object* v_foundPanic_4689_, lean_object* v_as_4690_, lean_object* v_as_x27_4691_, lean_object* v_b_4692_, lean_object* v_a_4693_, lean_object* v___y_4694_, lean_object* v___y_4695_, lean_object* v___y_4696_){
_start:
{
uint8_t v_foundPanic_boxed_4697_; uint8_t v_b_boxed_4698_; lean_object* v_res_4699_; 
v_foundPanic_boxed_4697_ = lean_unbox(v_foundPanic_4689_);
v_b_boxed_4698_ = lean_unbox(v_b_4692_);
v_res_4699_ = l_List_forIn_x27_loop___at___00Lean_Elab_Tactic_GuardMsgs_elabGuardPanic_spec__1(v_foundPanic_boxed_4697_, v_as_4690_, v_as_x27_4691_, v_b_boxed_4698_, v_a_4693_, v___y_4694_, v___y_4695_);
lean_dec(v___y_4695_);
lean_dec_ref(v___y_4694_);
lean_dec(v_as_x27_4691_);
lean_dec(v_as_4690_);
return v_res_4699_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1(){
_start:
{
lean_object* v___x_4708_; lean_object* v___x_4709_; lean_object* v___x_4710_; lean_object* v___x_4711_; lean_object* v___x_4712_; 
v___x_4708_ = l_Lean_Elab_Command_commandElabAttribute;
v___x_4709_ = ((lean_object*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___closed__1));
v___x_4710_ = ((lean_object*)(l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___closed__1));
v___x_4711_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___boxed), 4, 0);
v___x_4712_ = l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_4708_, v___x_4709_, v___x_4710_, v___x_4711_);
return v___x_4712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1___boxed(lean_object* v_a_4713_){
_start:
{
lean_object* v_res_4714_; 
v_res_4714_ = l___private_Lean_Elab_GuardMsgs_0__Lean_Elab_Tactic_GuardMsgs_elabGuardPanic___regBuiltin_Lean_Elab_Tactic_GuardMsgs_elabGuardPanic__1();
return v_res_4714_;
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
