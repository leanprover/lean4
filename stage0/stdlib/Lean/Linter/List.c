// Lean compiler output
// Module: Lean.Linter.List
// Imports: public import Lean.Linter.Basic public import Lean.Elab.InfoTree.Util import Lean.Linter.Init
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Elab_Info_stx(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_local_ctx_find(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_deepestNodes___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Command_getScope___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
extern lean_object* l_Lean_Elab_Command_instInhabitedScope_default;
lean_object* l_List_head_x21___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_MessageLog_hasErrors(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_withSetOptionIn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Command_addLinter(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "indexVariables"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(140, 104, 174, 176, 68, 7, 230, 32)}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 106, .m_capacity = 106, .m_length = 105, .m_data = "Validate that variables appearing as an index (e.g. in `xs[i]` or `xs.take i`) are only `i`, `j`, or `k`."};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Linter"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(250, 37, 25, 55, 115, 214, 21, 187)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(15, 84, 189, 165, 50, 238, 102, 128)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(157, 17, 204, 51, 209, 5, 242, 167)}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_linter_indexVariables;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "listVariables"};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(210, 104, 103, 104, 246, 30, 91, 67)}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "Validate that all `List`/`Array`/`Vector` variables use allowed names."};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(250, 37, 25, 55, 115, 214, 21, 187)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(15, 84, 189, 165, 50, 238, 102, 128)}};
static const lean_ctor_object l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__0_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(43, 141, 236, 21, 178, 9, 197, 167)}};
static const lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_linter_listVariables;
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Linter_List_numericalIndices___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__0 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__0_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__1 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "zipIdx"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__2 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__2_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__3_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(136, 194, 118, 33, 195, 222, 129, 117)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__3 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__3_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eraseIdx!"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__4 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__4_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__5_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(222, 140, 125, 199, 125, 185, 235, 149)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__5 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__5_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "shrink"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__6 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__6_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__7_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__6_value),LEAN_SCALAR_PTR_LITERAL(18, 53, 16, 214, 100, 18, 191, 53)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__7 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__7_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "drop"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__8 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__8_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__9_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__8_value),LEAN_SCALAR_PTR_LITERAL(222, 63, 213, 104, 51, 86, 254, 30)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__9 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__9_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "take"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__10 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__10_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__11_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__10_value),LEAN_SCALAR_PTR_LITERAL(65, 23, 32, 164, 148, 92, 18, 72)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__11 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__11_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__12_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(188, 166, 17, 216, 125, 179, 132, 222)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__12 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__12_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eraseIdx"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__13 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__13_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__14_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(166, 201, 72, 71, 56, 255, 95, 19)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__14 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__14_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__15_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__8_value),LEAN_SCALAR_PTR_LITERAL(106, 246, 106, 249, 224, 85, 68, 146)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__15 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__15_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__16_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__10_value),LEAN_SCALAR_PTR_LITERAL(205, 25, 66, 234, 231, 175, 30, 225)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__16 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__16_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Vector"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__17 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__18_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__2_value),LEAN_SCALAR_PTR_LITERAL(8, 73, 216, 63, 47, 97, 234, 251)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__18 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__18_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__19_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__4_value),LEAN_SCALAR_PTR_LITERAL(94, 254, 191, 187, 182, 154, 189, 137)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__19 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__19_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__20_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__6_value),LEAN_SCALAR_PTR_LITERAL(146, 195, 13, 75, 237, 215, 49, 91)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__20 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__20_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__21_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__8_value),LEAN_SCALAR_PTR_LITERAL(94, 145, 198, 121, 56, 216, 207, 226)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__21 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__21_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__22_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__10_value),LEAN_SCALAR_PTR_LITERAL(193, 48, 133, 103, 235, 147, 189, 166)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__22 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__22_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "modify"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__23 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__23_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__24_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__23_value),LEAN_SCALAR_PTR_LITERAL(190, 5, 193, 94, 64, 205, 30, 70)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__24 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__24_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "eraseIdxIfInBounds"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__25 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__25_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__26_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__25_value),LEAN_SCALAR_PTR_LITERAL(136, 5, 10, 10, 176, 131, 36, 61)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__26 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__26_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__27_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(114, 229, 173, 144, 205, 255, 115, 251)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__27 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__27_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "insertIdx!"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__28 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__28_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__29_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__28_value),LEAN_SCALAR_PTR_LITERAL(67, 172, 64, 217, 46, 187, 199, 144)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__29 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__29_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "insertIdxIfInBounds"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__30 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__30_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__31_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__30_value),LEAN_SCALAR_PTR_LITERAL(94, 238, 180, 209, 138, 243, 59, 10)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__31 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__31_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "setIfInBounds"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__32 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__32_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__33_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__33_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__32_value),LEAN_SCALAR_PTR_LITERAL(76, 176, 191, 100, 168, 104, 38, 199)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__33 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__33_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "extract"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__34 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__34_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__35_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__34_value),LEAN_SCALAR_PTR_LITERAL(31, 2, 177, 81, 29, 192, 186, 111)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__35 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__35_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__36_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__23_value),LEAN_SCALAR_PTR_LITERAL(138, 2, 71, 43, 166, 133, 203, 68)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__36 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__36_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "insertIdx"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__37 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__37_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__38_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__37_value),LEAN_SCALAR_PTR_LITERAL(123, 109, 244, 207, 23, 221, 99, 50)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__38 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__38_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "set"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__39 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__39_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__40_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__39_value),LEAN_SCALAR_PTR_LITERAL(149, 125, 231, 31, 126, 57, 111, 88)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__40 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__40_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__41_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__28_value),LEAN_SCALAR_PTR_LITERAL(195, 186, 242, 84, 73, 231, 33, 9)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__41 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__41_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__42_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__13_value),LEAN_SCALAR_PTR_LITERAL(242, 235, 217, 48, 226, 81, 229, 53)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__42 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__42_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__43_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__32_value),LEAN_SCALAR_PTR_LITERAL(204, 22, 185, 115, 150, 146, 40, 66)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__43 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__43_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__44_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__34_value),LEAN_SCALAR_PTR_LITERAL(159, 211, 128, 175, 184, 40, 61, 64)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__44 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__44_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "swap"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__45 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__45_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__46_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__45_value),LEAN_SCALAR_PTR_LITERAL(65, 76, 162, 254, 94, 72, 66, 28)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__46 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__46_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__47_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__47_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__37_value),LEAN_SCALAR_PTR_LITERAL(71, 53, 94, 141, 60, 249, 54, 14)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__47 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__47_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "uset"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__48 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__48_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__49_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__48_value),LEAN_SCALAR_PTR_LITERAL(94, 60, 218, 202, 150, 167, 67, 245)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__49 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__49_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__50_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__39_value),LEAN_SCALAR_PTR_LITERAL(9, 27, 248, 22, 165, 105, 163, 43)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__50 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__50_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__51_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__51_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__45_value),LEAN_SCALAR_PTR_LITERAL(193, 189, 102, 247, 123, 80, 42, 233)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__51 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__51_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__52_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__52_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__37_value),LEAN_SCALAR_PTR_LITERAL(199, 187, 43, 91, 128, 145, 22, 210)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__52 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__52_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__53_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__53_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__39_value),LEAN_SCALAR_PTR_LITERAL(137, 108, 233, 253, 150, 184, 88, 232)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__53 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__53_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "GetElem\?"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__54 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__54_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "getElem\?"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__55 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__55_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__54_value),LEAN_SCALAR_PTR_LITERAL(76, 182, 194, 21, 171, 76, 210, 17)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__56_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__55_value),LEAN_SCALAR_PTR_LITERAL(53, 231, 183, 124, 210, 168, 65, 205)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__56 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__56_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "GetElem"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__57 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__57_value;
static const lean_string_object l_Lean_Linter_List_numericalIndices___lam__2___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "getElem"};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__58 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__58_value;
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__59_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__57_value),LEAN_SCALAR_PTR_LITERAL(111, 233, 51, 226, 114, 128, 218, 11)}};
static const lean_ctor_object l_Lean_Linter_List_numericalIndices___lam__2___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__59_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__58_value),LEAN_SCALAR_PTR_LITERAL(194, 164, 165, 74, 8, 252, 37, 122)}};
static const lean_object* l_Lean_Linter_List_numericalIndices___lam__2___closed__59 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__59_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_List_numericalIndices___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_numericalIndices___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_numericalIndices___closed__0 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___closed__0_value;
static const lean_closure_object l_Lean_Linter_List_numericalIndices___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_numericalIndices___lam__1, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_numericalIndices___closed__1 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___closed__1_value;
static const lean_closure_object l_Lean_Linter_List_numericalIndices___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_numericalIndices___lam__2___boxed, .m_arity = 5, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalIndices___closed__0_value),((lean_object*)&l_Lean_Linter_List_numericalIndices___closed__1_value)} };
static const lean_object* l_Lean_Linter_List_numericalIndices___closed__2 = (const lean_object*)&l_Lean_Linter_List_numericalIndices___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__0(lean_object*);
static const lean_string_object l_Lean_Linter_List_numericalWidths___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "range"};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__0 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 77, 183, 229, 104, 240, 130, 241)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__1 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__1_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__2_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 123, 231, 181, 109, 241, 236, 140)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__2 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__3_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 67, 17, 14, 131, 131, 189, 98)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__3 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__3_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__4 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__4_value;
static const lean_string_object l_Lean_Linter_List_numericalWidths___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "range'"};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__5 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__5_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__6_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(112, 223, 146, 83, 118, 136, 28, 110)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__6 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__6_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(240, 208, 10, 228, 248, 70, 168, 150)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__7 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__7_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__8_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(36, 105, 217, 127, 193, 8, 191, 52)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__8 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__8_value;
static const lean_string_object l_Lean_Linter_List_numericalWidths___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "replicate"};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__9 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(209, 122, 98, 30, 71, 224, 237, 30)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__10_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(235, 65, 196, 76, 247, 95, 193, 213)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__10 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__10_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__11_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(107, 168, 147, 224, 100, 148, 41, 41)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__11 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__11_value;
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Linter_List_numericalWidths___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__12_value_aux_0),((lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__9_value),LEAN_SCALAR_PTR_LITERAL(247, 254, 27, 73, 83, 86, 207, 8)}};
static const lean_object* l_Lean_Linter_List_numericalWidths___lam__1___closed__12 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___lam__1___closed__12_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_List_numericalWidths___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_numericalWidths___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_numericalWidths___closed__0 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___closed__0_value;
static const lean_closure_object l_Lean_Linter_List_numericalWidths___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_numericalWidths___lam__1___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Linter_List_numericalWidths___closed__0_value)} };
static const lean_object* l_Lean_Linter_List_numericalWidths___closed__1 = (const lean_object*)&l_Lean_Linter_List_numericalWidths___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths(lean_object*);
static const lean_string_object l_Lean_Linter_List_bitVecWidths___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Linter_List_bitVecWidths___lam__0___closed__0 = (const lean_object*)&l_Lean_Linter_List_bitVecWidths___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Linter_List_bitVecWidths___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_bitVecWidths___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l_Lean_Linter_List_bitVecWidths___lam__0___closed__1 = (const lean_object*)&l_Lean_Linter_List_bitVecWidths___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_List_bitVecWidths___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_bitVecWidths___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_bitVecWidths___closed__0 = (const lean_object*)&l_Lean_Linter_List_bitVecWidths___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths(lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "₁"};
static const lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1(lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "₂"};
static const lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2(lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "₃"};
static const lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3(lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "₄"};
static const lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4(lean_object*);
static const lean_string_object l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_stripBinderName(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "i"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__0 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__0_value;
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "j"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__1 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__1_value;
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__2 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__2_value;
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "start"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__3 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__3_value;
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "stop"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__4 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__4_value;
static const lean_string_object l_Lean_Linter_List_allowedIndices___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "step"};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__5 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__5_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__6 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__6_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__4_value),((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__6_value)}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__7 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__7_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__3_value),((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__7_value)}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__8 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__8_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__2_value),((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__8_value)}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__9 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__9_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__1_value),((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__9_value)}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__10 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__10_value;
static const lean_ctor_object l_Lean_Linter_List_allowedIndices___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__0_value),((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__10_value)}};
static const lean_object* l_Lean_Linter_List_allowedIndices___closed__11 = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__11_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedIndices = (const lean_object*)&l_Lean_Linter_List_allowedIndices___closed__11_value;
static const lean_string_object l_Lean_Linter_List_allowedWidths___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "n"};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__0 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__0_value;
static const lean_string_object l_Lean_Linter_List_allowedWidths___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "m"};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__1 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__1_value;
static const lean_string_object l_Lean_Linter_List_allowedWidths___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "l"};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__2 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__2_value;
static const lean_string_object l_Lean_Linter_List_allowedWidths___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "size"};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__3 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__3_value;
static const lean_ctor_object l_Lean_Linter_List_allowedWidths___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__4 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__4_value;
static const lean_ctor_object l_Lean_Linter_List_allowedWidths___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__2_value),((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__4_value)}};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__5 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__5_value;
static const lean_ctor_object l_Lean_Linter_List_allowedWidths___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedIndices___closed__2_value),((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__5_value)}};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__6 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__6_value;
static const lean_ctor_object l_Lean_Linter_List_allowedWidths___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__1_value),((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__6_value)}};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__7 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__7_value;
static const lean_ctor_object l_Lean_Linter_List_allowedWidths___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__0_value),((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__7_value)}};
static const lean_object* l_Lean_Linter_List_allowedWidths___closed__8 = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__8_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedWidths = (const lean_object*)&l_Lean_Linter_List_allowedWidths___closed__8_value;
static const lean_string_object l_Lean_Linter_List_allowedBitVecWidths___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "w"};
static const lean_object* l_Lean_Linter_List_allowedBitVecWidths___closed__0 = (const lean_object*)&l_Lean_Linter_List_allowedBitVecWidths___closed__0_value;
static const lean_ctor_object l_Lean_Linter_List_allowedBitVecWidths___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedBitVecWidths___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_List_allowedBitVecWidths___closed__1 = (const lean_object*)&l_Lean_Linter_List_allowedBitVecWidths___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedBitVecWidths = (const lean_object*)&l_Lean_Linter_List_allowedBitVecWidths___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___closed__0_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "Forbidden variable appearing as a width: use `n` or `m`: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "Forbidden variable appearing as a BitVec width: use `w`: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "Forbidden variable appearing as an index: use `i`, `j`, or `k`: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_indexLinter___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_indexLinter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_List_indexLinter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_indexLinter___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_indexLinter___closed__0 = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__0_value;
static const lean_closure_object l_Lean_Linter_List_indexLinter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withSetOptionIn___boxed, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_indexLinter___closed__0_value)} };
static const lean_object* l_Lean_Linter_List_indexLinter___closed__1 = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__1_value;
static const lean_string_object l_Lean_Linter_List_indexLinter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "indexLinter"};
static const lean_object* l_Lean_Linter_List_indexLinter___closed__2 = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__2_value;
static const lean_ctor_object l_Lean_Linter_List_indexLinter___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_List_indexLinter___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_indexLinter___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_List_indexLinter___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_indexLinter___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(250, 37, 25, 55, 115, 214, 21, 187)}};
static const lean_ctor_object l_Lean_Linter_List_indexLinter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_indexLinter___closed__3_value_aux_2),((lean_object*)&l_Lean_Linter_List_indexLinter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 166, 39, 65, 52, 244, 216, 94)}};
static const lean_object* l_Lean_Linter_List_indexLinter___closed__3 = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__3_value;
static const lean_ctor_object l_Lean_Linter_List_indexLinter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_List_indexLinter___closed__1_value),((lean_object*)&l_Lean_Linter_List_indexLinter___closed__3_value)}};
static const lean_object* l_Lean_Linter_List_indexLinter___closed__4 = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_indexLinter = (const lean_object*)&l_Lean_Linter_List_indexLinter___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "r"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__0 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__0_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__1 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__1_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "t"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__2 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__2_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "tl"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__3 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__3_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ws"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__4 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__4_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "xs"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__5 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__5_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ys"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__6 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__6_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "zs"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__7 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__7_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "as"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__8 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__8_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bs"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__9 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__9_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "cs"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__10 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__10_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ds"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__11 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__11_value;
static const lean_string_object l_Lean_Linter_List_allowedListNames___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "acc"};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__12 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__12_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__12_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__13 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__13_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__11_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__13_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__14 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__14_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__10_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__14_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__15 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__15_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__9_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__15_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__16 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__16_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__8_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__16_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__17 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__17_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__7_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__17_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__18 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__18_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__6_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__18_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__19 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__19_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__5_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__19_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__20 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__20_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__4_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__20_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__21 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__21_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__3_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__21_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__22 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__22_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__2_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__22_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__23 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__23_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__1_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__23_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__24 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__24_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__0_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__24_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__25 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__25_value;
static const lean_ctor_object l_Lean_Linter_List_allowedListNames___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_allowedWidths___closed__2_value),((lean_object*)&l_Lean_Linter_List_allowedListNames___closed__25_value)}};
static const lean_object* l_Lean_Linter_List_allowedListNames___closed__26 = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__26_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedListNames = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__26_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedArrayNames = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__21_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_allowedVectorNames = (const lean_object*)&l_Lean_Linter_List_allowedListNames___closed__21_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_List_binders___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Linter_List_binders___lam__0___closed__0 = (const lean_object*)&l_Lean_Linter_List_binders___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Linter_List_binders___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_binders___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_Linter_List_binders___lam__0___closed__1 = (const lean_object*)&l_Lean_Linter_List_binders___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Linter_List_binders___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_List_binders___lam__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Forbidden variable appearing as a `Array` name: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "xss"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_numericalIndices___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Forbidden variable appearing as a `List` name: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "L"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Forbidden variable appearing as a `Vector` name: "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_listVariablesLinter___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_List_listVariablesLinter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Linter_List_listVariablesLinter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Linter_List_listVariablesLinter___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Linter_List_listVariablesLinter___closed__0 = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__0_value;
static const lean_closure_object l_Lean_Linter_List_listVariablesLinter___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withSetOptionIn___boxed, .m_arity = 6, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__0_value)} };
static const lean_object* l_Lean_Linter_List_listVariablesLinter___closed__1 = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__1_value;
static const lean_string_object l_Lean_Linter_List_listVariablesLinter___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "listVariablesLinter"};
static const lean_object* l_Lean_Linter_List_listVariablesLinter___closed__2 = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__2_value;
static const lean_ctor_object l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__5_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__6_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(200, 24, 215, 162, 183, 90, 3, 112)}};
static const lean_ctor_object l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__7_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(250, 37, 25, 55, 115, 214, 21, 187)}};
static const lean_ctor_object l_Lean_Linter_List_listVariablesLinter___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__3_value_aux_2),((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__2_value),LEAN_SCALAR_PTR_LITERAL(178, 104, 155, 83, 102, 4, 128, 194)}};
static const lean_object* l_Lean_Linter_List_listVariablesLinter___closed__3 = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__3_value;
static const lean_ctor_object l_Lean_Linter_List_listVariablesLinter___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__1_value),((lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__3_value)}};
static const lean_object* l_Lean_Linter_List_listVariablesLinter___closed__4 = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__4_value;
LEAN_EXPORT const lean_object* l_Lean_Linter_List_listVariablesLinter = (const lean_object*)&l_Lean_Linter_List_listVariablesLinter___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__2_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_));
v___x_43_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__8_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0(v___x_42_, v___x_43_, v___x_44_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4____boxed(lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4_();
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_66_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__1_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_));
v___x_67_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__3_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_));
v___x_68_ = ((lean_object*)(l___private_Lean_Linter_List_0__Lean_Linter_List_initFn___closed__4_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4__spec__0(v___x_66_, v___x_67_, v___x_68_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4____boxed(lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4_();
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__0(lean_object* v_i_73_){
_start:
{
lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_74_ = lean_box(0);
v___x_75_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_75_, 0, v_i_73_);
lean_ctor_set(v___x_75_, 1, v___x_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__1(lean_object* v_i_76_, lean_object* v_j_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_78_ = lean_box(0);
v___x_79_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_79_, 0, v_j_77_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
v___x_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_80_, 0, v_i_76_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(lean_object* v_i_81_, lean_object* v_stx_82_, lean_object* v_a_83_, lean_object* v_a_84_){
_start:
{
if (!lean_is_scalar(v_a_83_))
{
lean_object* v_head_86_; 
v_head_86_ = lean_ctor_get(v_a_83_, 0);
if (lean_obj_tag(v_head_86_) == 1)
{
lean_object* v_tail_87_; lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_102_; 
lean_inc_ref(v_head_86_);
v_tail_87_ = lean_ctor_get(v_a_83_, 1);
v_isSharedCheck_102_ = !lean_is_exclusive(v_a_83_);
if (v_isSharedCheck_102_ == 0)
{
lean_object* v_unused_103_; 
v_unused_103_ = lean_ctor_get(v_a_83_, 0);
lean_dec(v_unused_103_);
v___x_89_ = v_a_83_;
v_isShared_90_ = v_isSharedCheck_102_;
goto v_resetjp_88_;
}
else
{
lean_inc(v_tail_87_);
lean_dec(v_a_83_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_102_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v_fvarId_91_; lean_object* v_lctx_92_; lean_object* v___x_93_; 
v_fvarId_91_ = lean_ctor_get(v_head_86_, 0);
lean_inc(v_fvarId_91_);
lean_dec_ref_known(v_head_86_, 1);
v_lctx_92_ = lean_ctor_get(v_i_81_, 1);
v___x_93_ = lean_local_ctx_find(v_lctx_92_, v_fvarId_91_);
lean_dec(v_fvarId_91_);
if (!lean_is_scalar(v___x_93_))
{
lean_object* v_val_95_; lean_object* v___x_96_; lean_object* v___x_98_; 
v_val_95_ = lean_ctor_get(v___x_93_, 0);
lean_inc(v_val_95_);
lean_dec_ref_known(v___x_93_, 1);
v___x_96_ = l_Lean_LocalDecl_userName(v_val_95_);
lean_dec(v_val_95_);
lean_inc(v_stx_82_);
if (v_isShared_90_ == 0)
{
lean_ctor_set_tag(v___x_89_, 0);
lean_ctor_set(v___x_89_, 1, v___x_96_);
lean_ctor_set(v___x_89_, 0, v_stx_82_);
v___x_98_ = v___x_89_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_stx_82_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v___x_96_);
v___x_98_ = v_reuseFailAlloc_101_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
lean_object* v___x_99_; 
v___x_99_ = lean_array_push(v_a_84_, v___x_98_);
v_a_83_ = v_tail_87_;
v_a_84_ = v___x_99_;
goto _start;
}
}
else
{
lean_del_object(v___x_89_);
v_a_83_ = v_tail_87_;
goto _start;
}
}
}
else
{
lean_object* v_tail_104_; 
v_tail_104_ = lean_ctor_get(v_a_83_, 1);
lean_inc(v_tail_104_);
lean_dec_ref_known(v_a_83_, 2);
v_a_83_ = v_tail_104_;
goto _start;
}
}
else
{
lean_object* v___x_85_; 
lean_dec(v_stx_82_);
v___x_85_ = lean_array_to_list(v_a_84_);
return v___x_85_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0___boxed(lean_object* v_i_106_, lean_object* v_stx_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(v_i_106_, v_stx_107_, v_a_108_, v_a_109_);
lean_dec_ref(v_i_106_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__2(lean_object* v___f_246_, lean_object* v___f_247_, lean_object* v_x_248_, lean_object* v_info_249_, lean_object* v_x_250_){
_start:
{
if (lean_ptr_tag(v_info_249_) == 1)
{
lean_object* v_i_251_; lean_object* v_expr_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_i_251_ = lean_ctor_get(v_info_249_, 0);
lean_inc_ref(v_i_251_);
v_expr_252_ = lean_ctor_get(v_i_251_, 3);
v___x_253_ = l_Lean_Expr_cleanupAnnotations(v_expr_252_);
v___x_254_ = l_Lean_Expr_isApp(v___x_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; 
lean_dec_ref(v___x_253_);
lean_dec_ref_known(v_info_249_, 1);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_255_ = lean_box(0);
return v___x_255_;
}
else
{
lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_256_ = l_Lean_Expr_appFnCleanup___redArg(v___x_253_);
v___x_257_ = l_Lean_Expr_isApp(v___x_256_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; 
lean_dec_ref(v___x_256_);
lean_dec_ref(v___x_253_);
lean_dec_ref_known(v_info_249_, 1);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_258_ = lean_box(0);
return v___x_258_;
}
else
{
lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_259_ = l_Lean_Expr_appFnCleanup___redArg(v___x_256_);
v___x_260_ = l_Lean_Expr_isApp(v___x_259_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___x_253_);
lean_dec_ref_known(v_info_249_, 1);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_261_ = lean_box(0);
return v___x_261_;
}
else
{
lean_object* v_arg_262_; lean_object* v_stx_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_405_; 
v_arg_262_ = lean_ctor_get(v___x_253_, 1);
lean_inc_ref(v_arg_262_);
lean_dec_ref(v___x_253_);
v_stx_263_ = l_Lean_Elab_Info_stx(v_info_249_);
v_isSharedCheck_405_ = !lean_is_exclusive(v_info_249_);
if (v_isSharedCheck_405_ == 0)
{
lean_object* v_unused_406_; 
v_unused_406_ = lean_ctor_get(v_info_249_, 0);
lean_dec(v_unused_406_);
v___x_265_ = v_info_249_;
v_isShared_266_ = v_isSharedCheck_405_;
goto v_resetjp_264_;
}
else
{
lean_dec(v_info_249_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_405_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___y_268_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_275_ = l_Lean_Expr_appFnCleanup___redArg(v___x_259_);
v___x_276_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__3));
v___x_277_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__5));
v___x_279_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_278_);
if (v___x_279_ == 0)
{
lean_object* v___x_280_; uint8_t v___x_281_; 
v___x_280_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__7));
v___x_281_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_280_);
if (v___x_281_ == 0)
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__9));
v___x_283_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_284_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__11));
v___x_285_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__12));
v___x_287_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; uint8_t v___x_289_; 
v___x_288_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__14));
v___x_289_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_288_);
if (v___x_289_ == 0)
{
lean_object* v_arg_290_; lean_object* v___x_291_; uint8_t v___x_292_; 
v_arg_290_ = lean_ctor_get(v___x_256_, 1);
lean_inc_ref(v_arg_290_);
lean_dec_ref(v___x_256_);
v___x_291_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__15));
v___x_292_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_293_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__16));
v___x_294_ = l_Lean_Expr_isConstOf(v___x_275_, v___x_293_);
if (v___x_294_ == 0)
{
uint8_t v___x_295_; 
v___x_295_ = l_Lean_Expr_isApp(v___x_275_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; 
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_275_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_296_ = lean_box(0);
return v___x_296_;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_297_ = l_Lean_Expr_appFnCleanup___redArg(v___x_275_);
lean_dec_ref(v___x_275_);
v___x_298_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__18));
v___x_299_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__19));
v___x_301_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__20));
v___x_303_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_304_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__21));
v___x_305_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_304_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_306_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__22));
v___x_307_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_308_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__24));
v___x_309_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_310_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__26));
v___x_311_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_312_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__27));
v___x_313_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_312_);
if (v___x_313_ == 0)
{
lean_object* v___x_314_; uint8_t v___x_315_; 
v___x_314_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__29));
v___x_315_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v___x_316_; uint8_t v___x_317_; 
v___x_316_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__31));
v___x_317_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_316_);
if (v___x_317_ == 0)
{
lean_object* v___x_318_; uint8_t v___x_319_; 
v___x_318_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__33));
v___x_319_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_318_);
if (v___x_319_ == 0)
{
lean_object* v___x_320_; uint8_t v___x_321_; 
v___x_320_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__35));
v___x_321_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_320_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; uint8_t v___x_323_; 
v___x_322_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__36));
v___x_323_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_322_);
if (v___x_323_ == 0)
{
lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_324_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__38));
v___x_325_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__40));
v___x_327_ = l_Lean_Expr_isConstOf(v___x_297_, v___x_326_);
if (v___x_327_ == 0)
{
uint8_t v___x_328_; 
v___x_328_ = l_Lean_Expr_isApp(v___x_297_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_329_ = lean_box(0);
return v___x_329_;
}
else
{
lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; 
v___x_330_ = l_Lean_Expr_appFnCleanup___redArg(v___x_297_);
lean_dec_ref(v___x_297_);
v___x_331_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__41));
v___x_332_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_331_);
if (v___x_332_ == 0)
{
lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_333_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__42));
v___x_334_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_335_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__43));
v___x_336_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_335_);
if (v___x_336_ == 0)
{
lean_object* v___x_337_; uint8_t v___x_338_; 
v___x_337_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__44));
v___x_338_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_337_);
if (v___x_338_ == 0)
{
lean_object* v_arg_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_arg_339_ = lean_ctor_get(v___x_259_, 1);
lean_inc_ref(v_arg_339_);
lean_dec_ref(v___x_259_);
v___x_340_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__46));
v___x_341_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_340_);
if (v___x_341_ == 0)
{
lean_object* v___x_342_; uint8_t v___x_343_; 
v___x_342_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__47));
v___x_343_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_342_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; uint8_t v___x_345_; 
v___x_344_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__49));
v___x_345_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_344_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; uint8_t v___x_347_; 
v___x_346_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__50));
v___x_347_ = l_Lean_Expr_isConstOf(v___x_330_, v___x_346_);
if (v___x_347_ == 0)
{
uint8_t v___x_348_; 
v___x_348_ = l_Lean_Expr_isApp(v___x_330_);
if (v___x_348_ == 0)
{
lean_object* v___x_349_; 
lean_dec_ref(v_arg_339_);
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_290_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_349_ = lean_box(0);
return v___x_349_;
}
else
{
lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___x_352_; 
v___x_350_ = l_Lean_Expr_appFnCleanup___redArg(v___x_330_);
lean_dec_ref(v___x_330_);
v___x_351_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__51));
v___x_352_ = l_Lean_Expr_isConstOf(v___x_350_, v___x_351_);
if (v___x_352_ == 0)
{
lean_object* v___x_353_; uint8_t v___x_354_; 
lean_dec_ref(v___f_247_);
v___x_353_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__52));
v___x_354_ = l_Lean_Expr_isConstOf(v___x_350_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__53));
v___x_356_ = l_Lean_Expr_isConstOf(v___x_350_, v___x_355_);
if (v___x_356_ == 0)
{
uint8_t v___x_357_; 
lean_dec_ref(v_arg_339_);
v___x_357_ = l_Lean_Expr_isApp(v___x_350_);
if (v___x_357_ == 0)
{
lean_object* v___x_358_; 
lean_dec_ref(v___x_350_);
lean_dec_ref(v_arg_290_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_246_);
v___x_358_ = lean_box(0);
return v___x_358_;
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_359_ = l_Lean_Expr_appFnCleanup___redArg(v___x_350_);
lean_dec_ref(v___x_350_);
v___x_360_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__56));
v___x_361_ = l_Lean_Expr_isConstOf(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
uint8_t v___x_362_; 
lean_dec_ref(v_arg_262_);
v___x_362_ = l_Lean_Expr_isApp(v___x_359_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec_ref(v___x_359_);
lean_dec_ref(v_arg_290_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_246_);
v___x_363_ = lean_box(0);
return v___x_363_;
}
else
{
lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = l_Lean_Expr_appFnCleanup___redArg(v___x_359_);
lean_dec_ref(v___x_359_);
v___x_365_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__59));
v___x_366_ = l_Lean_Expr_isConstOf(v___x_364_, v___x_365_);
lean_dec_ref(v___x_364_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; 
lean_dec_ref(v_arg_290_);
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_i_251_);
lean_dec_ref(v___f_246_);
v___x_367_ = lean_box(0);
return v___x_367_;
}
else
{
lean_object* v___x_368_; 
v___x_368_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_368_;
goto v___jp_267_;
}
}
}
else
{
lean_object* v___x_369_; 
lean_dec_ref(v___x_359_);
lean_dec_ref(v_arg_290_);
v___x_369_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_369_;
goto v___jp_267_;
}
}
}
else
{
lean_object* v___x_370_; 
lean_dec_ref(v___x_350_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v_arg_262_);
v___x_370_ = lean_apply_1(v___f_246_, v_arg_339_);
v___y_268_ = v___x_370_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_371_; 
lean_dec_ref(v___x_350_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v_arg_262_);
v___x_371_ = lean_apply_1(v___f_246_, v_arg_339_);
v___y_268_ = v___x_371_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_372_; 
lean_dec_ref(v___x_350_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___f_246_);
v___x_372_ = lean_apply_2(v___f_247_, v_arg_339_, v_arg_290_);
v___y_268_ = v___x_372_;
goto v___jp_267_;
}
}
}
else
{
lean_object* v___x_373_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___f_247_);
v___x_373_ = lean_apply_1(v___f_246_, v_arg_339_);
v___y_268_ = v___x_373_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_374_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___f_247_);
v___x_374_ = lean_apply_1(v___f_246_, v_arg_339_);
v___y_268_ = v___x_374_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_375_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___f_247_);
v___x_375_ = lean_apply_1(v___f_246_, v_arg_339_);
v___y_268_ = v___x_375_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_376_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___f_246_);
v___x_376_ = lean_apply_2(v___f_247_, v_arg_339_, v_arg_290_);
v___y_268_ = v___x_376_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_377_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_246_);
v___x_377_ = lean_apply_2(v___f_247_, v_arg_290_, v_arg_262_);
v___y_268_ = v___x_377_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_378_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_378_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_378_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_379_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_379_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_379_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_380_; 
lean_dec_ref(v___x_330_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_380_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_380_;
goto v___jp_267_;
}
}
}
else
{
lean_object* v___x_381_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_381_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_381_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_382_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_382_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_382_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_383_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_383_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_383_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_384_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_246_);
v___x_384_ = lean_apply_2(v___f_247_, v_arg_290_, v_arg_262_);
v___y_268_ = v___x_384_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_385_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_385_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_385_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_386_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_386_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_386_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_387_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_387_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_387_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_388_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_388_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_388_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_389_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_389_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_389_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_390_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_390_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_390_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_391_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_391_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_391_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_392_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_392_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_392_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_393_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_393_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_393_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_394_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_394_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_394_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_395_; 
lean_dec_ref(v___x_297_);
lean_dec_ref(v_arg_290_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_395_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_395_;
goto v___jp_267_;
}
}
}
else
{
lean_object* v___x_396_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_396_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_396_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_397_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___f_247_);
v___x_397_ = lean_apply_1(v___f_246_, v_arg_290_);
v___y_268_ = v___x_397_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_398_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_398_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_398_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_399_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_399_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_399_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_400_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_400_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_400_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_401_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_401_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_401_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_402_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_402_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_402_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_403_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_403_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_403_;
goto v___jp_267_;
}
}
else
{
lean_object* v___x_404_; 
lean_dec_ref(v___x_275_);
lean_dec_ref(v___x_259_);
lean_dec_ref(v___x_256_);
lean_dec_ref(v___f_247_);
v___x_404_ = lean_apply_1(v___f_246_, v_arg_262_);
v___y_268_ = v___x_404_;
goto v___jp_267_;
}
v___jp_267_:
{
if (lean_obj_tag(v___y_268_) == 0)
{
lean_object* v___x_269_; 
lean_del_object(v___x_265_);
lean_dec(v_stx_263_);
lean_dec_ref(v_i_251_);
v___x_269_ = lean_box(0);
return v___x_269_;
}
else
{
lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_270_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_271_ = l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(v_i_251_, v_stx_263_, v___y_268_, v___x_270_);
lean_dec_ref(v_i_251_);
if (v_isShared_266_ == 0)
{
lean_ctor_set(v___x_265_, 0, v___x_271_);
v___x_273_ = v___x_265_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_271_);
v___x_273_ = v_reuseFailAlloc_274_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
return v___x_273_;
}
}
}
}
}
}
}
}
else
{
lean_object* v___x_407_; 
lean_dec_ref(v_info_249_);
lean_dec_ref(v___f_247_);
lean_dec_ref(v___f_246_);
v___x_407_ = lean_box(0);
return v___x_407_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices___lam__2___boxed(lean_object* v___f_408_, lean_object* v___f_409_, lean_object* v_x_410_, lean_object* v_info_411_, lean_object* v_x_412_){
_start:
{
lean_object* v_res_413_; 
v_res_413_ = l_Lean_Linter_List_numericalIndices___lam__2(v___f_408_, v___f_409_, v_x_410_, v_info_411_, v_x_412_);
lean_dec_ref(v_x_412_);
lean_dec_ref(v_x_410_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__1(lean_object* v_a_414_, lean_object* v_a_415_){
_start:
{
if (!lean_is_scalar(v_a_414_))
{
lean_object* v_head_417_; lean_object* v_tail_418_; lean_object* v___x_419_; 
v_head_417_ = lean_ctor_get(v_a_414_, 0);
lean_inc(v_head_417_);
v_tail_418_ = lean_ctor_get(v_a_414_, 1);
lean_inc(v_tail_418_);
lean_dec_ref_known(v_a_414_, 2);
v___x_419_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_415_, v_head_417_);
v_a_414_ = v_tail_418_;
v_a_415_ = v___x_419_;
goto _start;
}
else
{
lean_object* v___x_416_; 
v___x_416_ = lean_array_to_list(v_a_415_);
return v___x_416_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalIndices(lean_object* v_t_426_){
_start:
{
lean_object* v___f_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___f_427_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___closed__2));
v___x_428_ = l_Lean_Elab_InfoTree_deepestNodes___redArg(v___f_427_, v_t_426_);
v___x_429_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_430_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__1(v___x_428_, v___x_429_);
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__0(lean_object* v_n_431_){
_start:
{
lean_object* v___x_432_; lean_object* v___x_433_; 
v___x_432_ = lean_box(0);
v___x_433_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_433_, 0, v_n_431_);
lean_ctor_set(v___x_433_, 1, v___x_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__1(lean_object* v___f_466_, lean_object* v_x_467_, lean_object* v_info_468_, lean_object* v_x_469_){
_start:
{
if (lean_ptr_tag(v_info_468_) == 1)
{
lean_object* v_i_470_; lean_object* v_expr_471_; lean_object* v___x_472_; uint8_t v___x_473_; 
v_i_470_ = lean_ctor_get(v_info_468_, 0);
lean_inc_ref(v_i_470_);
v_expr_471_ = lean_ctor_get(v_i_470_, 3);
v___x_472_ = l_Lean_Expr_cleanupAnnotations(v_expr_471_);
v___x_473_ = l_Lean_Expr_isApp(v___x_472_);
if (v___x_473_ == 0)
{
lean_object* v___x_474_; 
lean_dec_ref(v___x_472_);
lean_dec_ref_known(v_info_468_, 1);
lean_dec_ref(v_i_470_);
lean_dec_ref(v___f_466_);
v___x_474_ = lean_box(0);
return v___x_474_;
}
else
{
lean_object* v_arg_475_; lean_object* v_stx_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_527_; 
v_arg_475_ = lean_ctor_get(v___x_472_, 1);
lean_inc_ref(v_arg_475_);
v_stx_476_ = l_Lean_Elab_Info_stx(v_info_468_);
v_isSharedCheck_527_ = !lean_is_exclusive(v_info_468_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; 
v_unused_528_ = lean_ctor_get(v_info_468_, 0);
lean_dec(v_unused_528_);
v___x_478_ = v_info_468_;
v_isShared_479_ = v_isSharedCheck_527_;
goto v_resetjp_477_;
}
else
{
lean_dec(v_info_468_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_527_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___y_481_; lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v___x_490_; 
v___x_488_ = l_Lean_Expr_appFnCleanup___redArg(v___x_472_);
lean_dec_ref(v___x_472_);
v___x_489_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__1));
v___x_490_ = l_Lean_Expr_isConstOf(v___x_488_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; uint8_t v___x_492_; 
v___x_491_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__2));
v___x_492_ = l_Lean_Expr_isConstOf(v___x_488_, v___x_491_);
if (v___x_492_ == 0)
{
lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__3));
v___x_494_ = l_Lean_Expr_isConstOf(v___x_488_, v___x_493_);
if (v___x_494_ == 0)
{
uint8_t v___x_495_; 
v___x_495_ = l_Lean_Expr_isApp(v___x_488_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; 
lean_dec_ref(v___x_488_);
lean_del_object(v___x_478_);
lean_dec(v_stx_476_);
lean_dec_ref(v_arg_475_);
lean_dec_ref(v_i_470_);
lean_dec_ref(v___f_466_);
v___x_496_ = lean_box(0);
return v___x_496_;
}
else
{
lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_497_ = l_Lean_Expr_appFnCleanup___redArg(v___x_488_);
v___x_498_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__4));
v___x_499_ = l_Lean_Expr_isConstOf(v___x_497_, v___x_498_);
if (v___x_499_ == 0)
{
uint8_t v___x_500_; 
lean_dec_ref(v_arg_475_);
v___x_500_ = l_Lean_Expr_isApp(v___x_497_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; 
lean_dec_ref(v___x_497_);
lean_dec_ref(v___x_488_);
lean_del_object(v___x_478_);
lean_dec(v_stx_476_);
lean_dec_ref(v_i_470_);
lean_dec_ref(v___f_466_);
v___x_501_ = lean_box(0);
return v___x_501_;
}
else
{
lean_object* v_arg_502_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v_arg_502_ = lean_ctor_get(v___x_488_, 1);
lean_inc_ref(v_arg_502_);
lean_dec_ref(v___x_488_);
v___x_503_ = l_Lean_Expr_appFnCleanup___redArg(v___x_497_);
lean_dec_ref(v___x_497_);
v___x_504_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__6));
v___x_505_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_506_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__7));
v___x_507_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_508_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__8));
v___x_509_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_508_);
if (v___x_509_ == 0)
{
lean_object* v___x_510_; uint8_t v___x_511_; 
v___x_510_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__10));
v___x_511_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_510_);
if (v___x_511_ == 0)
{
lean_object* v___x_512_; uint8_t v___x_513_; 
v___x_512_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__11));
v___x_513_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_514_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__12));
v___x_515_ = l_Lean_Expr_isConstOf(v___x_503_, v___x_514_);
lean_dec_ref(v___x_503_);
if (v___x_515_ == 0)
{
lean_object* v___x_516_; 
lean_dec_ref(v_arg_502_);
lean_del_object(v___x_478_);
lean_dec(v_stx_476_);
lean_dec_ref(v_i_470_);
lean_dec_ref(v___f_466_);
v___x_516_ = lean_box(0);
return v___x_516_;
}
else
{
lean_object* v___x_517_; 
v___x_517_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_517_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_518_; 
lean_dec_ref(v___x_503_);
v___x_518_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_518_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_519_; 
lean_dec_ref(v___x_503_);
v___x_519_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_519_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_520_; 
lean_dec_ref(v___x_503_);
v___x_520_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_520_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_521_; 
lean_dec_ref(v___x_503_);
v___x_521_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_521_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_522_; 
lean_dec_ref(v___x_503_);
v___x_522_ = lean_apply_1(v___f_466_, v_arg_502_);
v___y_481_ = v___x_522_;
goto v___jp_480_;
}
}
}
else
{
lean_object* v___x_523_; 
lean_dec_ref(v___x_497_);
lean_dec_ref(v___x_488_);
v___x_523_ = lean_apply_1(v___f_466_, v_arg_475_);
v___y_481_ = v___x_523_;
goto v___jp_480_;
}
}
}
else
{
lean_object* v___x_524_; 
lean_dec_ref(v___x_488_);
v___x_524_ = lean_apply_1(v___f_466_, v_arg_475_);
v___y_481_ = v___x_524_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_525_; 
lean_dec_ref(v___x_488_);
v___x_525_ = lean_apply_1(v___f_466_, v_arg_475_);
v___y_481_ = v___x_525_;
goto v___jp_480_;
}
}
else
{
lean_object* v___x_526_; 
lean_dec_ref(v___x_488_);
v___x_526_ = lean_apply_1(v___f_466_, v_arg_475_);
v___y_481_ = v___x_526_;
goto v___jp_480_;
}
v___jp_480_:
{
if (lean_obj_tag(v___y_481_) == 0)
{
lean_object* v___x_482_; 
lean_del_object(v___x_478_);
lean_dec(v_stx_476_);
lean_dec_ref(v_i_470_);
v___x_482_ = lean_box(0);
return v___x_482_;
}
else
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_486_; 
v___x_483_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_484_ = l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(v_i_470_, v_stx_476_, v___y_481_, v___x_483_);
lean_dec_ref(v_i_470_);
if (v_isShared_479_ == 0)
{
lean_ctor_set(v___x_478_, 0, v___x_484_);
v___x_486_ = v___x_478_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v___x_484_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
}
}
}
else
{
lean_object* v___x_529_; 
lean_dec_ref(v_info_468_);
lean_dec_ref(v___f_466_);
v___x_529_ = lean_box(0);
return v___x_529_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths___lam__1___boxed(lean_object* v___f_530_, lean_object* v_x_531_, lean_object* v_info_532_, lean_object* v_x_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Lean_Linter_List_numericalWidths___lam__1(v___f_530_, v_x_531_, v_info_532_, v_x_533_);
lean_dec_ref(v_x_533_);
lean_dec_ref(v_x_531_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_numericalWidths(lean_object* v_t_538_){
_start:
{
lean_object* v___f_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___f_539_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___closed__1));
v___x_540_ = l_Lean_Elab_InfoTree_deepestNodes___redArg(v___f_539_, v_t_538_);
v___x_541_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_542_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__1(v___x_540_, v___x_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths___lam__0(lean_object* v_x_546_, lean_object* v_info_547_, lean_object* v_x_548_){
_start:
{
if (lean_ptr_tag(v_info_547_) == 1)
{
lean_object* v_i_549_; lean_object* v_expr_550_; lean_object* v___x_551_; uint8_t v___x_552_; 
v_i_549_ = lean_ctor_get(v_info_547_, 0);
lean_inc_ref(v_i_549_);
v_expr_550_ = lean_ctor_get(v_i_549_, 3);
v___x_551_ = l_Lean_Expr_cleanupAnnotations(v_expr_550_);
v___x_552_ = l_Lean_Expr_isApp(v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_553_; 
lean_dec_ref(v___x_551_);
lean_dec_ref_known(v_info_547_, 1);
lean_dec_ref(v_i_549_);
v___x_553_ = lean_box(0);
return v___x_553_;
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_554_ = l_Lean_Expr_appFnCleanup___redArg(v___x_551_);
v___x_555_ = ((lean_object*)(l_Lean_Linter_List_bitVecWidths___lam__0___closed__1));
v___x_556_ = l_Lean_Expr_isConstOf(v___x_554_, v___x_555_);
lean_dec_ref(v___x_554_);
if (v___x_556_ == 0)
{
lean_object* v___x_557_; 
lean_dec_ref(v___x_551_);
lean_dec_ref_known(v_info_547_, 1);
lean_dec_ref(v_i_549_);
v___x_557_ = lean_box(0);
return v___x_557_;
}
else
{
lean_object* v_arg_558_; lean_object* v_stx_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_570_; 
v_arg_558_ = lean_ctor_get(v___x_551_, 1);
lean_inc_ref(v_arg_558_);
lean_dec_ref(v___x_551_);
v_stx_559_ = l_Lean_Elab_Info_stx(v_info_547_);
v_isSharedCheck_570_ = !lean_is_exclusive(v_info_547_);
if (v_isSharedCheck_570_ == 0)
{
lean_object* v_unused_571_; 
v_unused_571_ = lean_ctor_get(v_info_547_, 0);
lean_dec(v_unused_571_);
v___x_561_ = v_info_547_;
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
else
{
lean_dec(v_info_547_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_570_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_568_; 
v___x_563_ = lean_box(0);
v___x_564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_564_, 0, v_arg_558_);
lean_ctor_set(v___x_564_, 1, v___x_563_);
v___x_565_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_566_ = l_List_filterMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__0(v_i_549_, v_stx_559_, v___x_564_, v___x_565_);
lean_dec_ref(v_i_549_);
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v___x_566_);
v___x_568_ = v___x_561_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v___x_566_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
}
else
{
lean_object* v___x_572_; 
lean_dec_ref(v_info_547_);
v___x_572_ = lean_box(0);
return v___x_572_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths___lam__0___boxed(lean_object* v_x_573_, lean_object* v_info_574_, lean_object* v_x_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Lean_Linter_List_bitVecWidths___lam__0(v_x_573_, v_info_574_, v_x_575_);
lean_dec_ref(v_x_575_);
lean_dec_ref(v_x_573_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_bitVecWidths(lean_object* v_t_578_){
_start:
{
lean_object* v___f_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v___f_579_ = ((lean_object*)(l_Lean_Linter_List_bitVecWidths___closed__0));
v___x_580_ = l_Lean_Elab_InfoTree_deepestNodes___redArg(v___f_579_, v_t_578_);
v___x_581_ = ((lean_object*)(l_Lean_Linter_List_numericalIndices___lam__2___closed__0));
v___x_582_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Linter_List_numericalIndices_spec__1(v___x_580_, v___x_581_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1(lean_object* v_s_584_){
_start:
{
lean_object* v_str_585_; lean_object* v_startInclusive_586_; lean_object* v_endExclusive_587_; lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v___x_590_; 
v_str_585_ = lean_ctor_get(v_s_584_, 0);
v_startInclusive_586_ = lean_ctor_get(v_s_584_, 1);
v_endExclusive_587_ = lean_ctor_get(v_s_584_, 2);
v___x_588_ = lean_unsigned_to_nat(3u);
v___x_589_ = lean_nat_sub(v_endExclusive_587_, v_startInclusive_586_);
v___x_590_ = lean_nat_dec_le(v___x_588_, v___x_589_);
if (v___x_590_ == 0)
{
lean_dec(v___x_589_);
return v_s_584_;
}
else
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; 
v___x_591_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1___closed__0));
v___x_592_ = lean_unsigned_to_nat(0u);
v___x_593_ = lean_nat_sub(v___x_589_, v___x_588_);
lean_dec(v___x_589_);
v___x_594_ = lean_nat_add(v_startInclusive_586_, v___x_593_);
v___x_595_ = lean_string_memcmp(v_str_585_, v___x_591_, v___x_594_, v___x_592_, v___x_588_);
lean_dec(v___x_594_);
if (v___x_595_ == 0)
{
lean_dec(v___x_593_);
return v_s_584_;
}
else
{
lean_object* v___x_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_604_; 
lean_inc(v_startInclusive_586_);
lean_inc_ref(v_str_585_);
v___x_596_ = l_String_Slice_pos_x21(v_s_584_, v___x_593_);
lean_dec(v___x_593_);
v_isSharedCheck_604_ = !lean_is_exclusive(v_s_584_);
if (v_isSharedCheck_604_ == 0)
{
lean_object* v_unused_605_; lean_object* v_unused_606_; lean_object* v_unused_607_; 
v_unused_605_ = lean_ctor_get(v_s_584_, 2);
lean_dec(v_unused_605_);
v_unused_606_ = lean_ctor_get(v_s_584_, 1);
lean_dec(v_unused_606_);
v_unused_607_ = lean_ctor_get(v_s_584_, 0);
lean_dec(v_unused_607_);
v___x_598_ = v_s_584_;
v_isShared_599_ = v_isSharedCheck_604_;
goto v_resetjp_597_;
}
else
{
lean_dec(v_s_584_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_604_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_600_ = lean_nat_add(v_startInclusive_586_, v___x_596_);
lean_dec(v___x_596_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 2, v___x_600_);
v___x_602_ = v___x_598_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_str_585_);
lean_ctor_set(v_reuseFailAlloc_603_, 1, v_startInclusive_586_);
lean_ctor_set(v_reuseFailAlloc_603_, 2, v___x_600_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2(lean_object* v_s_609_){
_start:
{
lean_object* v_str_610_; lean_object* v_startInclusive_611_; lean_object* v_endExclusive_612_; lean_object* v___x_613_; lean_object* v___x_614_; uint8_t v___x_615_; 
v_str_610_ = lean_ctor_get(v_s_609_, 0);
v_startInclusive_611_ = lean_ctor_get(v_s_609_, 1);
v_endExclusive_612_ = lean_ctor_get(v_s_609_, 2);
v___x_613_ = lean_unsigned_to_nat(3u);
v___x_614_ = lean_nat_sub(v_endExclusive_612_, v_startInclusive_611_);
v___x_615_ = lean_nat_dec_le(v___x_613_, v___x_614_);
if (v___x_615_ == 0)
{
lean_dec(v___x_614_);
return v_s_609_;
}
else
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v___x_620_; 
v___x_616_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2___closed__0));
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_nat_sub(v___x_614_, v___x_613_);
lean_dec(v___x_614_);
v___x_619_ = lean_nat_add(v_startInclusive_611_, v___x_618_);
v___x_620_ = lean_string_memcmp(v_str_610_, v___x_616_, v___x_619_, v___x_617_, v___x_613_);
lean_dec(v___x_619_);
if (v___x_620_ == 0)
{
lean_dec(v___x_618_);
return v_s_609_;
}
else
{
lean_object* v___x_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_629_; 
lean_inc(v_startInclusive_611_);
lean_inc_ref(v_str_610_);
v___x_621_ = l_String_Slice_pos_x21(v_s_609_, v___x_618_);
lean_dec(v___x_618_);
v_isSharedCheck_629_ = !lean_is_exclusive(v_s_609_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; lean_object* v_unused_631_; lean_object* v_unused_632_; 
v_unused_630_ = lean_ctor_get(v_s_609_, 2);
lean_dec(v_unused_630_);
v_unused_631_ = lean_ctor_get(v_s_609_, 1);
lean_dec(v_unused_631_);
v_unused_632_ = lean_ctor_get(v_s_609_, 0);
lean_dec(v_unused_632_);
v___x_623_ = v_s_609_;
v_isShared_624_ = v_isSharedCheck_629_;
goto v_resetjp_622_;
}
else
{
lean_dec(v_s_609_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_629_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
lean_object* v___x_625_; lean_object* v___x_627_; 
v___x_625_ = lean_nat_add(v_startInclusive_611_, v___x_621_);
lean_dec(v___x_621_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 2, v___x_625_);
v___x_627_ = v___x_623_;
goto v_reusejp_626_;
}
else
{
lean_object* v_reuseFailAlloc_628_; 
v_reuseFailAlloc_628_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_628_, 0, v_str_610_);
lean_ctor_set(v_reuseFailAlloc_628_, 1, v_startInclusive_611_);
lean_ctor_set(v_reuseFailAlloc_628_, 2, v___x_625_);
v___x_627_ = v_reuseFailAlloc_628_;
goto v_reusejp_626_;
}
v_reusejp_626_:
{
return v___x_627_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3(lean_object* v_s_634_){
_start:
{
lean_object* v_str_635_; lean_object* v_startInclusive_636_; lean_object* v_endExclusive_637_; lean_object* v___x_638_; lean_object* v___x_639_; uint8_t v___x_640_; 
v_str_635_ = lean_ctor_get(v_s_634_, 0);
v_startInclusive_636_ = lean_ctor_get(v_s_634_, 1);
v_endExclusive_637_ = lean_ctor_get(v_s_634_, 2);
v___x_638_ = lean_unsigned_to_nat(3u);
v___x_639_ = lean_nat_sub(v_endExclusive_637_, v_startInclusive_636_);
v___x_640_ = lean_nat_dec_le(v___x_638_, v___x_639_);
if (v___x_640_ == 0)
{
lean_dec(v___x_639_);
return v_s_634_;
}
else
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_641_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3___closed__0));
v___x_642_ = lean_unsigned_to_nat(0u);
v___x_643_ = lean_nat_sub(v___x_639_, v___x_638_);
lean_dec(v___x_639_);
v___x_644_ = lean_nat_add(v_startInclusive_636_, v___x_643_);
v___x_645_ = lean_string_memcmp(v_str_635_, v___x_641_, v___x_644_, v___x_642_, v___x_638_);
lean_dec(v___x_644_);
if (v___x_645_ == 0)
{
lean_dec(v___x_643_);
return v_s_634_;
}
else
{
lean_object* v___x_646_; lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_654_; 
lean_inc(v_startInclusive_636_);
lean_inc_ref(v_str_635_);
v___x_646_ = l_String_Slice_pos_x21(v_s_634_, v___x_643_);
lean_dec(v___x_643_);
v_isSharedCheck_654_ = !lean_is_exclusive(v_s_634_);
if (v_isSharedCheck_654_ == 0)
{
lean_object* v_unused_655_; lean_object* v_unused_656_; lean_object* v_unused_657_; 
v_unused_655_ = lean_ctor_get(v_s_634_, 2);
lean_dec(v_unused_655_);
v_unused_656_ = lean_ctor_get(v_s_634_, 1);
lean_dec(v_unused_656_);
v_unused_657_ = lean_ctor_get(v_s_634_, 0);
lean_dec(v_unused_657_);
v___x_648_ = v_s_634_;
v_isShared_649_ = v_isSharedCheck_654_;
goto v_resetjp_647_;
}
else
{
lean_dec(v_s_634_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_654_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_650_; lean_object* v___x_652_; 
v___x_650_ = lean_nat_add(v_startInclusive_636_, v___x_646_);
lean_dec(v___x_646_);
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 2, v___x_650_);
v___x_652_ = v___x_648_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v_str_635_);
lean_ctor_set(v_reuseFailAlloc_653_, 1, v_startInclusive_636_);
lean_ctor_set(v_reuseFailAlloc_653_, 2, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4(lean_object* v_s_659_){
_start:
{
lean_object* v_str_660_; lean_object* v_startInclusive_661_; lean_object* v_endExclusive_662_; lean_object* v___x_663_; lean_object* v___x_664_; uint8_t v___x_665_; 
v_str_660_ = lean_ctor_get(v_s_659_, 0);
v_startInclusive_661_ = lean_ctor_get(v_s_659_, 1);
v_endExclusive_662_ = lean_ctor_get(v_s_659_, 2);
v___x_663_ = lean_unsigned_to_nat(3u);
v___x_664_ = lean_nat_sub(v_endExclusive_662_, v_startInclusive_661_);
v___x_665_ = lean_nat_dec_le(v___x_663_, v___x_664_);
if (v___x_665_ == 0)
{
lean_dec(v___x_664_);
return v_s_659_;
}
else
{
lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v___x_666_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4___closed__0));
v___x_667_ = lean_unsigned_to_nat(0u);
v___x_668_ = lean_nat_sub(v___x_664_, v___x_663_);
lean_dec(v___x_664_);
v___x_669_ = lean_nat_add(v_startInclusive_661_, v___x_668_);
v___x_670_ = lean_string_memcmp(v_str_660_, v___x_666_, v___x_669_, v___x_667_, v___x_663_);
lean_dec(v___x_669_);
if (v___x_670_ == 0)
{
lean_dec(v___x_668_);
return v_s_659_;
}
else
{
lean_object* v___x_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_679_; 
lean_inc(v_startInclusive_661_);
lean_inc_ref(v_str_660_);
v___x_671_ = l_String_Slice_pos_x21(v_s_659_, v___x_668_);
lean_dec(v___x_668_);
v_isSharedCheck_679_ = !lean_is_exclusive(v_s_659_);
if (v_isSharedCheck_679_ == 0)
{
lean_object* v_unused_680_; lean_object* v_unused_681_; lean_object* v_unused_682_; 
v_unused_680_ = lean_ctor_get(v_s_659_, 2);
lean_dec(v_unused_680_);
v_unused_681_ = lean_ctor_get(v_s_659_, 1);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v_s_659_, 0);
lean_dec(v_unused_682_);
v___x_673_ = v_s_659_;
v_isShared_674_ = v_isSharedCheck_679_;
goto v_resetjp_672_;
}
else
{
lean_dec(v_s_659_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_679_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_675_; lean_object* v___x_677_; 
v___x_675_ = lean_nat_add(v_startInclusive_661_, v___x_671_);
lean_dec(v___x_671_);
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 2, v___x_675_);
v___x_677_ = v___x_673_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_678_; 
v_reuseFailAlloc_678_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_678_, 0, v_str_660_);
lean_ctor_set(v_reuseFailAlloc_678_, 1, v_startInclusive_661_);
lean_ctor_set(v_reuseFailAlloc_678_, 2, v___x_675_);
v___x_677_ = v_reuseFailAlloc_678_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
return v___x_677_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg(lean_object* v_s_684_){
_start:
{
lean_object* v_str_685_; lean_object* v_startInclusive_686_; lean_object* v_endExclusive_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v_str_685_ = lean_ctor_get(v_s_684_, 0);
v_startInclusive_686_ = lean_ctor_get(v_s_684_, 1);
v_endExclusive_687_ = lean_ctor_get(v_s_684_, 2);
v___x_688_ = lean_unsigned_to_nat(1u);
v___x_689_ = lean_nat_sub(v_endExclusive_687_, v_startInclusive_686_);
v___x_690_ = lean_nat_dec_le(v___x_688_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec(v___x_689_);
return v_s_684_;
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; uint8_t v___x_695_; 
v___x_691_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg___closed__0));
v___x_692_ = lean_unsigned_to_nat(0u);
v___x_693_ = lean_nat_sub(v___x_689_, v___x_688_);
lean_dec(v___x_689_);
v___x_694_ = lean_nat_add(v_startInclusive_686_, v___x_693_);
v___x_695_ = lean_string_memcmp(v_str_685_, v___x_691_, v___x_694_, v___x_692_, v___x_688_);
lean_dec(v___x_694_);
if (v___x_695_ == 0)
{
lean_dec(v___x_693_);
return v_s_684_;
}
else
{
lean_object* v___x_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_704_; 
lean_inc(v_startInclusive_686_);
lean_inc_ref(v_str_685_);
v___x_696_ = l_String_Slice_pos_x21(v_s_684_, v___x_693_);
lean_dec(v___x_693_);
v_isSharedCheck_704_ = !lean_is_exclusive(v_s_684_);
if (v_isSharedCheck_704_ == 0)
{
lean_object* v_unused_705_; lean_object* v_unused_706_; lean_object* v_unused_707_; 
v_unused_705_ = lean_ctor_get(v_s_684_, 2);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_s_684_, 1);
lean_dec(v_unused_706_);
v_unused_707_ = lean_ctor_get(v_s_684_, 0);
lean_dec(v_unused_707_);
v___x_698_ = v_s_684_;
v_isShared_699_ = v_isSharedCheck_704_;
goto v_resetjp_697_;
}
else
{
lean_dec(v_s_684_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_704_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_700_ = lean_nat_add(v_startInclusive_686_, v___x_696_);
lean_dec(v___x_696_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 2, v___x_700_);
v___x_702_ = v___x_698_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_703_; 
v_reuseFailAlloc_703_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_703_, 0, v_str_685_);
lean_ctor_set(v_reuseFailAlloc_703_, 1, v_startInclusive_686_);
lean_ctor_set(v_reuseFailAlloc_703_, 2, v___x_700_);
v___x_702_ = v_reuseFailAlloc_703_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
return v___x_702_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0(lean_object* v_s_708_, lean_object* v_pat_709_){
_start:
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___x_710_ = lean_unsigned_to_nat(0u);
v___x_711_ = lean_string_utf8_byte_size(v_s_708_);
v___x_712_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_712_, 0, v_s_708_);
lean_ctor_set(v___x_712_, 1, v___x_710_);
lean_ctor_set(v___x_712_, 2, v___x_711_);
v___x_713_ = l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg(v___x_712_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0___boxed(lean_object* v_s_714_, lean_object* v_pat_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0(v_s_714_, v_pat_715_);
lean_dec_ref(v_pat_715_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_stripBinderName(lean_object* v_s_717_){
_start:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v_str_724_; lean_object* v_startInclusive_725_; lean_object* v_endExclusive_726_; lean_object* v___x_727_; 
v___x_718_ = ((lean_object*)(l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg___closed__0));
v___x_719_ = l_String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0(v_s_717_, v___x_718_);
v___x_720_ = l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__1(v___x_719_);
v___x_721_ = l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__2(v___x_720_);
v___x_722_ = l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__3(v___x_721_);
v___x_723_ = l_String_Slice_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__4(v___x_722_);
v_str_724_ = lean_ctor_get(v___x_723_, 0);
lean_inc_ref(v_str_724_);
v_startInclusive_725_ = lean_ctor_get(v___x_723_, 1);
lean_inc(v_startInclusive_725_);
v_endExclusive_726_ = lean_ctor_get(v___x_723_, 2);
lean_inc(v_endExclusive_726_);
lean_dec_ref(v___x_723_);
v___x_727_ = lean_string_utf8_extract_fast(v_str_724_, v_startInclusive_725_, v_endExclusive_726_);
lean_dec(v_endExclusive_726_);
lean_dec(v_startInclusive_725_);
lean_dec_ref(v_str_724_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0(lean_object* v_pat_728_, lean_object* v_s_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___redArg(v_s_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0___boxed(lean_object* v_pat_731_, lean_object* v_s_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_String_Slice_dropSuffix___at___00String_dropSuffix___at___00Lean_Linter_List_stripBinderName_spec__0_spec__0(v_pat_731_, v_s_732_);
lean_dec_ref(v_pat_731_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(lean_object* v___y_784_){
_start:
{
lean_object* v___x_786_; lean_object* v_infoState_787_; lean_object* v_trees_788_; uint8_t v_tag_789_; 
v___x_786_ = lean_st_ref_get(v___y_784_);
v_infoState_787_ = lean_ctor_get(v___x_786_, 8);
lean_inc_ref(v_infoState_787_);
lean_dec(v___x_786_);
v_trees_788_ = lean_ctor_get(v_infoState_787_, 2);
lean_inc_ref(v_trees_788_);
lean_dec_ref(v_infoState_787_);
v_tag_789_ = 0;
struct lean_results_1 _res = {v_trees_788_, v_tag_789_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg___boxed(lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(v___y_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_790_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0(lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
return l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(v___y_794_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___boxed(lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v_res_801_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0(v___y_798_, v___y_799_);
v_res_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_801_, 0, _res.v0);
}
lean_dec(v___y_799_);
lean_dec_ref(v___y_798_);
return v_res_801_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9(lean_object* v_opts_802_, lean_object* v_opt_803_){
_start:
{
lean_object* v_name_804_; lean_object* v_defValue_805_; lean_object* v_map_806_; lean_object* v___x_807_; 
v_name_804_ = lean_ctor_get(v_opt_803_, 0);
v_defValue_805_ = lean_ctor_get(v_opt_803_, 1);
v_map_806_ = lean_ctor_get(v_opts_802_, 0);
v___x_807_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_806_, v_name_804_);
if (!lean_is_scalar(v___x_807_))
{
lean_object* v_val_809_; 
v_val_809_ = lean_ctor_get(v___x_807_, 0);
lean_inc(v_val_809_);
lean_dec_ref_known(v___x_807_, 1);
if (lean_obj_tag(v_val_809_) == 1)
{
uint8_t v_v_810_; 
v_v_810_ = lean_ctor_get_uint8(v_val_809_, 0);
lean_dec_ref_known(v_val_809_, 0);
return v_v_810_;
}
else
{
uint8_t v___x_811_; 
lean_dec(v_val_809_);
v___x_811_ = lean_unbox(v_defValue_805_);
return v___x_811_;
}
}
else
{
uint8_t v___x_808_; 
v___x_808_ = lean_unbox(v_defValue_805_);
return v___x_808_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9___boxed(lean_object* v_opts_812_, lean_object* v_opt_813_){
_start:
{
uint8_t v_res_814_; lean_object* v_r_815_; 
v_res_814_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9(v_opts_812_, v_opt_813_);
lean_dec_ref(v_opt_813_);
lean_dec_ref(v_opts_812_);
v_r_815_ = lean_box(v_res_814_);
return v_r_815_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0(uint8_t v_suppressElabErrors_817_, lean_object* v_x_818_){
_start:
{
if (lean_obj_tag(v_x_818_) == 1)
{
lean_object* v_pre_819_; 
v_pre_819_ = lean_ctor_get(v_x_818_, 0);
if (lean_obj_tag(v_pre_819_) == 0)
{
lean_object* v_str_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v_str_820_ = lean_ctor_get(v_x_818_, 1);
v___x_821_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___closed__0));
v___x_822_ = lean_string_dec_eq(v_str_820_, v___x_821_);
if (v___x_822_ == 0)
{
return v___x_822_;
}
else
{
return v_suppressElabErrors_817_;
}
}
else
{
uint8_t v___x_823_; 
v___x_823_ = 0;
return v___x_823_;
}
}
else
{
uint8_t v___x_824_; 
v___x_824_ = 0;
return v___x_824_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___boxed(lean_object* v_suppressElabErrors_825_, lean_object* v_x_826_){
_start:
{
uint8_t v_suppressElabErrors_boxed_827_; uint8_t v_res_828_; lean_object* v_r_829_; 
v_suppressElabErrors_boxed_827_ = lean_unbox(v_suppressElabErrors_825_);
v_res_828_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0(v_suppressElabErrors_boxed_827_, v_x_826_);
lean_dec(v_x_826_);
v_r_829_ = lean_box(v_res_828_);
return v_r_829_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_830_; 
v___x_830_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_830_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1(void){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__0);
v___x_832_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
return v___x_832_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2(void){
_start:
{
lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_833_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1);
v___x_834_ = lean_unsigned_to_nat(0u);
v___x_835_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
lean_ctor_set(v___x_835_, 2, v___x_834_);
lean_ctor_set(v___x_835_, 3, v___x_834_);
lean_ctor_set(v___x_835_, 4, v___x_833_);
lean_ctor_set(v___x_835_, 5, v___x_833_);
lean_ctor_set(v___x_835_, 6, v___x_833_);
lean_ctor_set(v___x_835_, 7, v___x_833_);
lean_ctor_set(v___x_835_, 8, v___x_833_);
lean_ctor_set(v___x_835_, 9, v___x_833_);
lean_ctor_set(v___x_835_, 10, v___x_833_);
return v___x_835_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_unsigned_to_nat(32u);
v___x_837_ = lean_mk_empty_array_with_capacity(v___x_836_);
v___x_838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
return v___x_838_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4(void){
_start:
{
size_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_839_ = ((size_t)5ULL);
v___x_840_ = lean_unsigned_to_nat(0u);
v___x_841_ = lean_unsigned_to_nat(32u);
v___x_842_ = lean_mk_empty_array_with_capacity(v___x_841_);
v___x_843_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__3);
v___x_844_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_844_, 0, v___x_843_);
lean_ctor_set(v___x_844_, 1, v___x_842_);
lean_ctor_set(v___x_844_, 2, v___x_840_);
lean_ctor_set(v___x_844_, 3, v___x_840_);
lean_ctor_set_usize(v___x_844_, 4, v___x_839_);
return v___x_844_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_845_ = lean_box(1);
v___x_846_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__4);
v___x_847_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__1);
v___x_848_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v___x_846_);
lean_ctor_set(v___x_848_, 2, v___x_845_);
return v___x_848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg(lean_object* v_msgData_849_, lean_object* v___y_850_){
_start:
{
lean_object* v___x_852_; lean_object* v_env_853_; uint8_t v___x_854_; lean_object* v_env_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v_scopes_858_; lean_object* v___x_859_; lean_object* v_opts_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; uint8_t v_tag_865_; 
v___x_852_ = lean_st_ref_get(v___y_850_);
v_env_853_ = lean_ctor_get(v___x_852_, 0);
lean_inc_ref(v_env_853_);
lean_dec(v___x_852_);
v___x_854_ = 0;
v_env_855_ = l_Lean_Environment_setRecordingDeps(v_env_853_, v___x_854_);
v___x_856_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_857_ = lean_st_ref_get(v___y_850_);
v_scopes_858_ = lean_ctor_get(v___x_857_, 2);
lean_inc(v_scopes_858_);
lean_dec(v___x_857_);
v___x_859_ = l_List_head_x21___redArg(v___x_856_, v_scopes_858_);
lean_dec(v_scopes_858_);
v_opts_860_ = lean_ctor_get(v___x_859_, 1);
lean_inc_ref(v_opts_860_);
lean_dec(v___x_859_);
v___x_861_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__2);
v___x_862_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5, &l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5_once, _init_l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___closed__5);
v___x_863_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_863_, 0, v_env_855_);
lean_ctor_set(v___x_863_, 1, v___x_861_);
lean_ctor_set(v___x_863_, 2, v___x_862_);
lean_ctor_set(v___x_863_, 3, v_opts_860_);
v___x_864_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_864_, 0, v___x_863_);
lean_ctor_set(v___x_864_, 1, v_msgData_849_);
v_tag_865_ = 0;
struct lean_results_1 _res = {v___x_864_, v_tag_865_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg___boxed(lean_object* v_msgData_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
lean_object* v_res_869_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg(v_msgData_866_, v___y_867_);
v_res_869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_869_, 0, _res.v0);
}
lean_dec(v___y_867_);
return v_res_869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3(lean_object* v_ref_871_, lean_object* v_msgData_872_, uint8_t v_severity_873_, uint8_t v_isSilent_874_, lean_object* v___y_875_, lean_object* v___y_876_){
_start:
{
uint8_t v___y_879_; lean_object* v___y_880_; uint8_t v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; uint8_t v___y_924_; lean_object* v___y_925_; uint8_t v___y_926_; lean_object* v___y_927_; uint8_t v___y_944_; uint8_t v___y_945_; lean_object* v___y_946_; lean_object* v___y_947_; uint8_t v___y_951_; uint8_t v___y_952_; uint8_t v___x_960_; uint8_t v___y_962_; uint8_t v___x_972_; 
v___x_960_ = 2;
v___x_972_ = l_Lean_instBEqMessageSeverity_beq(v_severity_873_, v___x_960_);
if (v___x_972_ == 0)
{
v___y_962_ = v___x_972_;
goto v___jp_961_;
}
else
{
uint8_t v___x_973_; 
lean_inc_ref(v_msgData_872_);
v___x_973_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_872_);
if (v___x_973_ == 0)
{
v___y_962_ = v___x_973_;
goto v___jp_961_;
}
else
{
lean_object* v___x_974_; uint8_t v_tag_975_; 
lean_dec_ref(v_msgData_872_);
v___x_974_ = lean_box(0);
v_tag_975_ = 0;
struct lean_results_1 _res = {v___x_974_, v_tag_975_};
return _res;
}
}
v___jp_878_:
{
lean_object* v___y_887_; uint8_t v___y_888_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_886_);
v___y_887_ = _res.v0;
v___y_888_ = _res.v1;
}
if (v___y_888_ == 0)
{
lean_object* v_currNamespace_889_; lean_object* v___y_890_; uint8_t v___y_891_; 
v_currNamespace_889_ = lean_ctor_get(v___y_887_, 2);
lean_inc(v_currNamespace_889_);
lean_dec(v___y_887_);
{
struct lean_results_1 _res = l_Lean_Elab_Command_getScope___redArg(v___y_886_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
if (v___y_891_ == 0)
{
lean_object* v_openDecls_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v_env_897_; lean_object* v_messages_898_; lean_object* v_scopes_899_; lean_object* v_usedQuotCtxts_900_; lean_object* v_nextMacroScope_901_; lean_object* v_maxRecDepth_902_; lean_object* v_ngen_903_; lean_object* v_auxDeclNGen_904_; lean_object* v_infoState_905_; lean_object* v_traceState_906_; lean_object* v_snapshotTasks_907_; lean_object* v_prevLinterStates_908_; lean_object* v_codeQualityEntryTasks_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_920_; 
v_openDecls_892_ = lean_ctor_get(v___y_890_, 3);
lean_inc(v_openDecls_892_);
lean_dec(v___y_890_);
v___x_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_893_, 0, v_currNamespace_889_);
lean_ctor_set(v___x_893_, 1, v_openDecls_892_);
v___x_894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_893_);
lean_ctor_set(v___x_894_, 1, v___y_885_);
lean_inc_ref(v___y_882_);
lean_inc_ref(v___y_884_);
v___x_895_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_895_, 0, v___y_884_);
lean_ctor_set(v___x_895_, 1, v___y_880_);
lean_ctor_set(v___x_895_, 2, v___y_883_);
lean_ctor_set(v___x_895_, 3, v___y_882_);
lean_ctor_set(v___x_895_, 4, v___x_894_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*5, v___y_881_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*5 + 1, v___y_879_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*5 + 2, v_isSilent_874_);
v___x_896_ = lean_st_ref_take(v___y_886_);
v_env_897_ = lean_ctor_get(v___x_896_, 0);
v_messages_898_ = lean_ctor_get(v___x_896_, 1);
v_scopes_899_ = lean_ctor_get(v___x_896_, 2);
v_usedQuotCtxts_900_ = lean_ctor_get(v___x_896_, 3);
v_nextMacroScope_901_ = lean_ctor_get(v___x_896_, 4);
v_maxRecDepth_902_ = lean_ctor_get(v___x_896_, 5);
v_ngen_903_ = lean_ctor_get(v___x_896_, 6);
v_auxDeclNGen_904_ = lean_ctor_get(v___x_896_, 7);
v_infoState_905_ = lean_ctor_get(v___x_896_, 8);
v_traceState_906_ = lean_ctor_get(v___x_896_, 9);
v_snapshotTasks_907_ = lean_ctor_get(v___x_896_, 10);
v_prevLinterStates_908_ = lean_ctor_get(v___x_896_, 11);
v_codeQualityEntryTasks_909_ = lean_ctor_get(v___x_896_, 12);
v_isSharedCheck_920_ = !lean_is_exclusive(v___x_896_);
if (v_isSharedCheck_920_ == 0)
{
v___x_911_ = v___x_896_;
v_isShared_912_ = v_isSharedCheck_920_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_codeQualityEntryTasks_909_);
lean_inc(v_prevLinterStates_908_);
lean_inc(v_snapshotTasks_907_);
lean_inc(v_traceState_906_);
lean_inc(v_infoState_905_);
lean_inc(v_auxDeclNGen_904_);
lean_inc(v_ngen_903_);
lean_inc(v_maxRecDepth_902_);
lean_inc(v_nextMacroScope_901_);
lean_inc(v_usedQuotCtxts_900_);
lean_inc(v_scopes_899_);
lean_inc(v_messages_898_);
lean_inc(v_env_897_);
lean_dec(v___x_896_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_920_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
v___x_913_ = lean_box(0);
v___x_914_ = l_Lean_MessageLog_add(v___x_895_, v_messages_898_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 1, v___x_914_);
v___x_916_ = v___x_911_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_919_; 
v_reuseFailAlloc_919_ = lean_alloc_ctor(0, 13, 0);
lean_ctor_set(v_reuseFailAlloc_919_, 0, v_env_897_);
lean_ctor_set(v_reuseFailAlloc_919_, 1, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_919_, 2, v_scopes_899_);
lean_ctor_set(v_reuseFailAlloc_919_, 3, v_usedQuotCtxts_900_);
lean_ctor_set(v_reuseFailAlloc_919_, 4, v_nextMacroScope_901_);
lean_ctor_set(v_reuseFailAlloc_919_, 5, v_maxRecDepth_902_);
lean_ctor_set(v_reuseFailAlloc_919_, 6, v_ngen_903_);
lean_ctor_set(v_reuseFailAlloc_919_, 7, v_auxDeclNGen_904_);
lean_ctor_set(v_reuseFailAlloc_919_, 8, v_infoState_905_);
lean_ctor_set(v_reuseFailAlloc_919_, 9, v_traceState_906_);
lean_ctor_set(v_reuseFailAlloc_919_, 10, v_snapshotTasks_907_);
lean_ctor_set(v_reuseFailAlloc_919_, 11, v_prevLinterStates_908_);
lean_ctor_set(v_reuseFailAlloc_919_, 12, v_codeQualityEntryTasks_909_);
v___x_916_ = v_reuseFailAlloc_919_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_917_; uint8_t v_tag_918_; 
v___x_917_ = lean_st_ref_put(v___y_886_, v___x_916_);
v_tag_918_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_918_};
return _res;
}
}
}
else
{
uint8_t v_tag_921_; 
lean_dec(v_currNamespace_889_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_880_);
v_tag_921_ = 1;
struct lean_results_1 _res = {v___y_890_, v_tag_921_};
return _res;
}
}
else
{
uint8_t v_tag_922_; 
lean_dec_ref(v___y_885_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_880_);
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_887_, v_tag_922_};
return _res;
}
}
v___jp_923_:
{
lean_object* v_fileName_928_; lean_object* v_fileMap_929_; uint8_t v_suppressElabErrors_930_; lean_object* v___x_931_; lean_object* v___f_932_; lean_object* v___x_933_; lean_object* v___y_934_; uint8_t v___y_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v_fileName_928_ = lean_ctor_get(v___y_875_, 0);
v_fileMap_929_ = lean_ctor_get(v___y_875_, 1);
v_suppressElabErrors_930_ = lean_ctor_get_uint8(v___y_875_, sizeof(void*)*10);
v___x_931_ = lean_box(v_suppressElabErrors_930_);
v___f_932_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_932_, 0, v___x_931_);
v___x_933_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_872_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg(v___x_933_, v___y_876_);
v___y_934_ = _res.v0;
v___y_935_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_929_, 2);
v___x_936_ = l_Lean_FileMap_toPosition(v_fileMap_929_, v___y_925_);
lean_dec(v___y_925_);
v___x_937_ = l_Lean_FileMap_toPosition(v_fileMap_929_, v___y_927_);
lean_dec(v___y_927_);
v___x_938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
v___x_939_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___closed__0));
if (v_suppressElabErrors_930_ == 0)
{
lean_dec_ref(v___f_932_);
v___y_879_ = v___y_924_;
v___y_880_ = v___x_936_;
v___y_881_ = v___y_926_;
v___y_882_ = v___x_939_;
v___y_883_ = v___x_938_;
v___y_884_ = v_fileName_928_;
v___y_885_ = v___y_934_;
v___y_886_ = v___y_876_;
goto v___jp_878_;
}
else
{
uint8_t v___x_940_; 
lean_inc(v___y_934_);
v___x_940_ = l_Lean_MessageData_hasTag(v___f_932_, v___y_934_);
if (v___x_940_ == 0)
{
lean_object* v___x_941_; uint8_t v_tag_942_; 
lean_dec_ref_known(v___x_938_, 1);
lean_dec_ref(v___x_936_);
lean_dec(v___y_934_);
v___x_941_ = lean_box(0);
v_tag_942_ = 0;
struct lean_results_1 _res = {v___x_941_, v_tag_942_};
return _res;
}
else
{
v___y_879_ = v___y_924_;
v___y_880_ = v___x_936_;
v___y_881_ = v___y_926_;
v___y_882_ = v___x_939_;
v___y_883_ = v___x_938_;
v___y_884_ = v_fileName_928_;
v___y_885_ = v___y_934_;
v___y_886_ = v___y_876_;
goto v___jp_878_;
}
}
}
v___jp_943_:
{
lean_object* v___x_948_; 
v___x_948_ = l_Lean_Syntax_getTailPos_x3f(v___y_946_, v___y_945_);
lean_dec(v___y_946_);
if (!lean_is_scalar(v___x_948_))
{
lean_object* v_val_949_; 
v_val_949_ = lean_ctor_get(v___x_948_, 0);
lean_inc(v_val_949_);
lean_dec_ref_known(v___x_948_, 1);
v___y_924_ = v___y_944_;
v___y_925_ = v___y_947_;
v___y_926_ = v___y_945_;
v___y_927_ = v_val_949_;
goto v___jp_923_;
}
else
{
lean_inc(v___y_947_);
v___y_924_ = v___y_944_;
v___y_925_ = v___y_947_;
v___y_926_ = v___y_945_;
v___y_927_ = v___y_947_;
goto v___jp_923_;
}
}
v___jp_950_:
{
lean_object* v___y_953_; uint8_t v___y_954_; 
{
struct lean_results_1 _res = l_Lean_Elab_Command_getRef___redArg(v___y_875_);
v___y_953_ = _res.v0;
v___y_954_ = _res.v1;
}
if (v___y_954_ == 0)
{
lean_object* v_ref_955_; lean_object* v___x_956_; 
v_ref_955_ = l_Lean_replaceRef(v_ref_871_, v___y_953_);
lean_dec(v___y_953_);
v___x_956_ = l_Lean_Syntax_getPos_x3f(v_ref_955_, v___y_951_);
if (!lean_is_scalar(v___x_956_))
{
lean_object* v_val_958_; 
v_val_958_ = lean_ctor_get(v___x_956_, 0);
lean_inc(v_val_958_);
lean_dec_ref_known(v___x_956_, 1);
v___y_944_ = v___y_952_;
v___y_945_ = v___y_951_;
v___y_946_ = v_ref_955_;
v___y_947_ = v_val_958_;
goto v___jp_943_;
}
else
{
lean_object* v___x_957_; 
v___x_957_ = lean_unsigned_to_nat(0u);
v___y_944_ = v___y_952_;
v___y_945_ = v___y_951_;
v___y_946_ = v_ref_955_;
v___y_947_ = v___x_957_;
goto v___jp_943_;
}
}
else
{
uint8_t v_tag_959_; 
lean_dec_ref(v_msgData_872_);
v_tag_959_ = 1;
struct lean_results_1 _res = {v___y_953_, v_tag_959_};
return _res;
}
}
v___jp_961_:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v_scopes_965_; lean_object* v___x_966_; lean_object* v_opts_967_; uint8_t v___x_968_; uint8_t v___x_969_; 
v___x_963_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_964_ = lean_st_ref_get(v___y_876_);
v_scopes_965_ = lean_ctor_get(v___x_964_, 2);
lean_inc(v_scopes_965_);
lean_dec(v___x_964_);
v___x_966_ = l_List_head_x21___redArg(v___x_963_, v_scopes_965_);
lean_dec(v_scopes_965_);
v_opts_967_ = lean_ctor_get(v___x_966_, 1);
lean_inc_ref(v_opts_967_);
lean_dec(v___x_966_);
v___x_968_ = 1;
v___x_969_ = l_Lean_instBEqMessageSeverity_beq(v_severity_873_, v___x_968_);
if (v___x_969_ == 0)
{
lean_dec_ref(v_opts_967_);
v___y_951_ = v___y_962_;
v___y_952_ = v_severity_873_;
goto v___jp_950_;
}
else
{
lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_970_ = l_Lean_warningAsError;
v___x_971_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__9(v_opts_967_, v___x_970_);
lean_dec_ref(v_opts_967_);
if (v___x_971_ == 0)
{
v___y_951_ = v___y_962_;
v___y_952_ = v_severity_873_;
goto v___jp_950_;
}
else
{
v___y_951_ = v___y_962_;
v___y_952_ = v___x_960_;
goto v___jp_950_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3___boxed(lean_object* v_ref_976_, lean_object* v_msgData_977_, lean_object* v_severity_978_, lean_object* v_isSilent_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_){
_start:
{
uint8_t v_severity_boxed_983_; uint8_t v_isSilent_boxed_984_; lean_object* v_res_985_; 
v_severity_boxed_983_ = lean_unbox(v_severity_978_);
v_isSilent_boxed_984_ = lean_unbox(v_isSilent_979_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3(v_ref_976_, v_msgData_977_, v_severity_boxed_983_, v_isSilent_boxed_984_, v___y_980_, v___y_981_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v_ref_976_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2(lean_object* v_ref_986_, lean_object* v_msgData_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
uint8_t v___x_991_; uint8_t v___x_992_; 
v___x_991_ = 1;
v___x_992_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3(v_ref_986_, v_msgData_987_, v___x_991_, v___x_992_, v___y_988_, v___y_989_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2___boxed(lean_object* v_ref_995_, lean_object* v_msgData_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2(v_ref_995_, v_msgData_996_, v___y_997_, v___y_998_);
v_res_1000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1000_, 0, _res.v0);
}
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v_ref_995_);
return v_res_1000_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__0));
v___x_1003_ = l_Lean_stringToMessageData(v___x_1002_);
return v___x_1003_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_1005_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__2));
v___x_1006_ = l_Lean_stringToMessageData(v___x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(lean_object* v_linterOption_1007_, lean_object* v_stx_1008_, lean_object* v_msg_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v_name_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1032_; 
v_name_1013_ = lean_ctor_get(v_linterOption_1007_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_linterOption_1007_);
if (v_isSharedCheck_1032_ == 0)
{
lean_object* v_unused_1033_; 
v_unused_1033_ = lean_ctor_get(v_linterOption_1007_, 1);
lean_dec(v_unused_1033_);
v___x_1015_ = v_linterOption_1007_;
v_isShared_1016_ = v_isSharedCheck_1032_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_name_1013_);
lean_dec(v_linterOption_1007_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1032_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1020_; 
v___x_1017_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1, &l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__1);
lean_inc(v_name_1013_);
v___x_1018_ = l_Lean_MessageData_ofName(v_name_1013_);
if (v_isShared_1016_ == 0)
{
lean_ctor_set_tag(v___x_1015_, 8);
lean_ctor_set(v___x_1015_, 1, v___x_1018_);
lean_ctor_set(v___x_1015_, 0, v___x_1017_);
v___x_1020_ = v___x_1015_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1017_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v_disable_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___y_1029_; uint8_t v___y_1030_; 
v___x_1021_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3, &l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___closed__3);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v_disable_1023_ = l_Lean_MessageData_note(v___x_1022_);
v___x_1024_ = l_Lean_Linter_linterMessageTag;
v___x_1025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1025_, 0, v_msg_1009_);
lean_ctor_set(v___x_1025_, 1, v_disable_1023_);
v___x_1026_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1027_, 0, v_name_1013_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
lean_inc(v_stx_1008_);
v___x_1028_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_1028_, 0, v_stx_1008_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2(v_stx_1008_, v___x_1028_, v___y_1010_, v___y_1011_);
v___y_1029_ = _res.v0;
v___y_1030_ = _res.v1;
}
lean_dec(v_stx_1008_);
struct lean_results_1 _res = {v___y_1029_, v___y_1030_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2___boxed(lean_object* v_linterOption_1034_, lean_object* v_stx_1035_, lean_object* v_msg_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v_linterOption_1034_, v_stx_1035_, v_msg_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1040_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(lean_object* v_a_1041_, lean_object* v_x_1042_){
_start:
{
if (!lean_is_scalar(v_x_1042_))
{
lean_object* v_head_1044_; lean_object* v_tail_1045_; uint8_t v___x_1046_; 
v_head_1044_ = lean_ctor_get(v_x_1042_, 0);
v_tail_1045_ = lean_ctor_get(v_x_1042_, 1);
v___x_1046_ = lean_string_dec_eq(v_a_1041_, v_head_1044_);
if (v___x_1046_ == 0)
{
v_x_1042_ = v_tail_1045_;
goto _start;
}
else
{
return v___x_1046_;
}
}
else
{
uint8_t v___x_1043_; 
v___x_1043_ = 0;
return v___x_1043_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1___boxed(lean_object* v_a_1048_, lean_object* v_x_1049_){
_start:
{
uint8_t v_res_1050_; lean_object* v_r_1051_; 
v_res_1050_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v_a_1048_, v_x_1049_);
lean_dec(v_x_1049_);
lean_dec_ref(v_a_1048_);
v_r_1051_ = lean_box(v_res_1050_);
return v_r_1051_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1053_; lean_object* v___x_1054_; 
v___x_1053_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__0));
v___x_1054_ = l_Lean_stringToMessageData(v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(lean_object* v_as_x27_1055_, lean_object* v_b_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
if (!lean_is_scalar(v_as_x27_1055_))
{
lean_object* v_head_1061_; lean_object* v_tail_1062_; lean_object* v_fst_1063_; lean_object* v_snd_1064_; lean_object* v___x_1065_; 
v_head_1061_ = lean_ctor_get(v_as_x27_1055_, 0);
v_tail_1062_ = lean_ctor_get(v_as_x27_1055_, 1);
v_fst_1063_ = lean_ctor_get(v_head_1061_, 0);
v_snd_1064_ = lean_ctor_get(v_head_1061_, 1);
v___x_1065_ = lean_box(0);
if (lean_obj_tag(v_snd_1064_) == 1)
{
lean_object* v_str_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; uint8_t v___x_1069_; 
v_str_1066_ = lean_ctor_get(v_snd_1064_, 1);
v___x_1067_ = ((lean_object*)(l_Lean_Linter_List_allowedWidths));
lean_inc_ref(v_str_1066_);
v___x_1068_ = l_Lean_Linter_List_stripBinderName(v_str_1066_);
v___x_1069_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_1068_, v___x_1067_);
lean_dec_ref(v___x_1068_);
if (v___x_1069_ == 0)
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___y_1074_; uint8_t v___y_1075_; 
v___x_1070_ = l_Lean_Linter_List_linter_indexVariables;
v___x_1071_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___closed__1);
lean_inc_ref(v_str_1066_);
v___x_1072_ = l_Lean_stringToMessageData(v_str_1066_);
v___x_1073_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1073_, 0, v___x_1071_);
lean_ctor_set(v___x_1073_, 1, v___x_1072_);
lean_inc(v_fst_1063_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_1070_, v_fst_1063_, v___x_1073_, v___y_1057_, v___y_1058_);
v___y_1074_ = _res.v0;
v___y_1075_ = _res.v1;
}
if (v___y_1075_ == 0)
{
lean_dec(v___y_1074_);
v_as_x27_1055_ = v_tail_1062_;
v_b_1056_ = v___x_1065_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1074_, v___y_1075_};
return _res;
}
}
else
{
v_as_x27_1055_ = v_tail_1062_;
v_b_1056_ = v___x_1065_;
goto _start;
}
}
else
{
v_as_x27_1055_ = v_tail_1062_;
v_b_1056_ = v___x_1065_;
goto _start;
}
}
else
{
uint8_t v_tag_1060_; 
v_tag_1060_ = 0;
struct lean_results_1 _res = {v_b_1056_, v_tag_1060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg___boxed(lean_object* v_as_x27_1082_, lean_object* v_b_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v_as_x27_1082_, v_b_1083_, v___y_1084_, v___y_1085_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v_as_x27_1082_);
return v_res_1087_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__0));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(lean_object* v_as_x27_1091_, lean_object* v_b_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
if (!lean_is_scalar(v_as_x27_1091_))
{
lean_object* v_head_1097_; lean_object* v_tail_1098_; lean_object* v_fst_1099_; lean_object* v_snd_1100_; lean_object* v___x_1101_; 
v_head_1097_ = lean_ctor_get(v_as_x27_1091_, 0);
v_tail_1098_ = lean_ctor_get(v_as_x27_1091_, 1);
v_fst_1099_ = lean_ctor_get(v_head_1097_, 0);
v_snd_1100_ = lean_ctor_get(v_head_1097_, 1);
v___x_1101_ = lean_box(0);
if (lean_obj_tag(v_snd_1100_) == 1)
{
lean_object* v_str_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_str_1102_ = lean_ctor_get(v_snd_1100_, 1);
v___x_1103_ = ((lean_object*)(l_Lean_Linter_List_allowedBitVecWidths));
lean_inc_ref(v_str_1102_);
v___x_1104_ = l_Lean_Linter_List_stripBinderName(v_str_1102_);
v___x_1105_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_1104_, v___x_1103_);
lean_dec_ref(v___x_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___y_1110_; uint8_t v___y_1111_; 
v___x_1106_ = l_Lean_Linter_List_linter_indexVariables;
v___x_1107_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___closed__1);
lean_inc_ref(v_str_1102_);
v___x_1108_ = l_Lean_stringToMessageData(v_str_1102_);
v___x_1109_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1109_, 0, v___x_1107_);
lean_ctor_set(v___x_1109_, 1, v___x_1108_);
lean_inc(v_fst_1099_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_1106_, v_fst_1099_, v___x_1109_, v___y_1093_, v___y_1094_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
lean_dec(v___y_1110_);
v_as_x27_1091_ = v_tail_1098_;
v_b_1092_ = v___x_1101_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1110_, v___y_1111_};
return _res;
}
}
else
{
v_as_x27_1091_ = v_tail_1098_;
v_b_1092_ = v___x_1101_;
goto _start;
}
}
else
{
v_as_x27_1091_ = v_tail_1098_;
v_b_1092_ = v___x_1101_;
goto _start;
}
}
else
{
uint8_t v_tag_1096_; 
v_tag_1096_ = 0;
struct lean_results_1 _res = {v_b_1092_, v_tag_1096_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg___boxed(lean_object* v_as_x27_1118_, lean_object* v_b_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v_as_x27_1118_, v_b_1119_, v___y_1120_, v___y_1121_);
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v_as_x27_1118_);
return v_res_1123_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__0));
v___x_1126_ = l_Lean_stringToMessageData(v___x_1125_);
return v___x_1126_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(lean_object* v_as_x27_1127_, lean_object* v_b_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
if (!lean_is_scalar(v_as_x27_1127_))
{
lean_object* v_head_1133_; lean_object* v_tail_1134_; lean_object* v_fst_1135_; lean_object* v_snd_1136_; lean_object* v___x_1137_; 
v_head_1133_ = lean_ctor_get(v_as_x27_1127_, 0);
v_tail_1134_ = lean_ctor_get(v_as_x27_1127_, 1);
v_fst_1135_ = lean_ctor_get(v_head_1133_, 0);
v_snd_1136_ = lean_ctor_get(v_head_1133_, 1);
v___x_1137_ = lean_box(0);
if (lean_obj_tag(v_snd_1136_) == 1)
{
lean_object* v_str_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; uint8_t v___x_1141_; 
v_str_1138_ = lean_ctor_get(v_snd_1136_, 1);
v___x_1139_ = ((lean_object*)(l_Lean_Linter_List_allowedIndices));
lean_inc_ref(v_str_1138_);
v___x_1140_ = l_Lean_Linter_List_stripBinderName(v_str_1138_);
v___x_1141_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_1140_, v___x_1139_);
lean_dec_ref(v___x_1140_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___y_1146_; uint8_t v___y_1147_; 
v___x_1142_ = l_Lean_Linter_List_linter_indexVariables;
v___x_1143_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___closed__1);
lean_inc_ref(v_str_1138_);
v___x_1144_ = l_Lean_stringToMessageData(v_str_1138_);
v___x_1145_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1143_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
lean_inc(v_fst_1135_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_1142_, v_fst_1135_, v___x_1145_, v___y_1129_, v___y_1130_);
v___y_1146_ = _res.v0;
v___y_1147_ = _res.v1;
}
if (v___y_1147_ == 0)
{
lean_dec(v___y_1146_);
v_as_x27_1127_ = v_tail_1134_;
v_b_1128_ = v___x_1137_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1146_, v___y_1147_};
return _res;
}
}
else
{
v_as_x27_1127_ = v_tail_1134_;
v_b_1128_ = v___x_1137_;
goto _start;
}
}
else
{
v_as_x27_1127_ = v_tail_1134_;
v_b_1128_ = v___x_1137_;
goto _start;
}
}
else
{
uint8_t v_tag_1132_; 
v_tag_1132_ = 0;
struct lean_results_1 _res = {v_b_1128_, v_tag_1132_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg___boxed(lean_object* v_as_x27_1154_, lean_object* v_b_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
lean_object* v_res_1159_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v_as_x27_1154_, v_b_1155_, v___y_1156_, v___y_1157_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v___y_1157_);
lean_dec_ref(v___y_1156_);
lean_dec(v_as_x27_1154_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13(lean_object* v_as_1163_, size_t v_sz_1164_, size_t v_i_1165_, lean_object* v_b_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_){
_start:
{
uint8_t v___x_1170_; 
v___x_1170_ = lean_usize_dec_lt(v_i_1165_, v_sz_1164_);
if (v___x_1170_ == 0)
{
uint8_t v_tag_1171_; 
v_tag_1171_ = 0;
struct lean_results_1 _res = {v_b_1166_, v_tag_1171_};
return _res;
}
else
{
lean_object* v___x_1172_; lean_object* v_a_1173_; lean_object* v___x_1174_; lean_object* v___y_1175_; uint8_t v___y_1176_; 
lean_dec_ref(v_b_1166_);
v___x_1172_ = lean_box(0);
v_a_1173_ = lean_array_uget_borrowed(v_as_1163_, v_i_1165_);
lean_inc(v_a_1173_);
v___x_1174_ = l_Lean_Linter_List_numericalIndices(v_a_1173_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v___x_1174_, v___x_1172_, v___y_1167_, v___y_1168_);
v___y_1175_ = _res.v0;
v___y_1176_ = _res.v1;
}
lean_dec(v___x_1174_);
if (v___y_1176_ == 0)
{
lean_object* v___x_1177_; lean_object* v___y_1178_; uint8_t v___y_1179_; 
lean_dec(v___y_1175_);
lean_inc(v_a_1173_);
v___x_1177_ = l_Lean_Linter_List_numericalWidths(v_a_1173_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v___x_1177_, v___x_1172_, v___y_1167_, v___y_1168_);
v___y_1178_ = _res.v0;
v___y_1179_ = _res.v1;
}
lean_dec(v___x_1177_);
if (v___y_1179_ == 0)
{
lean_object* v___x_1180_; lean_object* v___y_1181_; uint8_t v___y_1182_; 
lean_dec(v___y_1178_);
lean_inc(v_a_1173_);
v___x_1180_ = l_Lean_Linter_List_bitVecWidths(v_a_1173_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v___x_1180_, v___x_1172_, v___y_1167_, v___y_1168_);
v___y_1181_ = _res.v0;
v___y_1182_ = _res.v1;
}
lean_dec(v___x_1180_);
if (v___y_1182_ == 0)
{
lean_object* v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; 
lean_dec(v___y_1181_);
v___x_1183_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0));
v___x_1184_ = ((size_t)1ULL);
v___x_1185_ = lean_usize_add(v_i_1165_, v___x_1184_);
v_i_1165_ = v___x_1185_;
v_b_1166_ = v___x_1183_;
goto _start;
}
else
{
uint8_t v_tag_1188_; 
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1181_, v_tag_1188_};
return _res;
}
}
else
{
uint8_t v_tag_1189_; 
v_tag_1189_ = 1;
struct lean_results_1 _res = {v___y_1178_, v_tag_1189_};
return _res;
}
}
else
{
uint8_t v_tag_1190_; 
v_tag_1190_ = 1;
struct lean_results_1 _res = {v___y_1175_, v_tag_1190_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___boxed(lean_object* v_as_1191_, lean_object* v_sz_1192_, lean_object* v_i_1193_, lean_object* v_b_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_){
_start:
{
size_t v_sz_boxed_1198_; size_t v_i_boxed_1199_; lean_object* v_res_1200_; 
v_sz_boxed_1198_ = lean_unbox_usize(v_sz_1192_);
lean_dec(v_sz_1192_);
v_i_boxed_1199_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13(v_as_1191_, v_sz_boxed_1198_, v_i_boxed_1199_, v_b_1194_, v___y_1195_, v___y_1196_);
v_res_1200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1200_, 0, _res.v0);
}
lean_dec(v___y_1196_);
lean_dec_ref(v___y_1195_);
lean_dec_ref(v_as_1191_);
return v_res_1200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10(lean_object* v_as_1201_, size_t v_sz_1202_, size_t v_i_1203_, lean_object* v_b_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
uint8_t v___x_1208_; 
v___x_1208_ = lean_usize_dec_lt(v_i_1203_, v_sz_1202_);
if (v___x_1208_ == 0)
{
uint8_t v_tag_1209_; 
v_tag_1209_ = 0;
struct lean_results_1 _res = {v_b_1204_, v_tag_1209_};
return _res;
}
else
{
lean_object* v___x_1210_; lean_object* v_a_1211_; lean_object* v___x_1212_; lean_object* v___y_1213_; uint8_t v___y_1214_; 
lean_dec_ref(v_b_1204_);
v___x_1210_ = lean_box(0);
v_a_1211_ = lean_array_uget_borrowed(v_as_1201_, v_i_1203_);
lean_inc(v_a_1211_);
v___x_1212_ = l_Lean_Linter_List_numericalIndices(v_a_1211_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v___x_1212_, v___x_1210_, v___y_1205_, v___y_1206_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
lean_dec(v___x_1212_);
if (v___y_1214_ == 0)
{
lean_object* v___x_1215_; lean_object* v___y_1216_; uint8_t v___y_1217_; 
lean_dec(v___y_1213_);
lean_inc(v_a_1211_);
v___x_1215_ = l_Lean_Linter_List_numericalWidths(v_a_1211_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v___x_1215_, v___x_1210_, v___y_1205_, v___y_1206_);
v___y_1216_ = _res.v0;
v___y_1217_ = _res.v1;
}
lean_dec(v___x_1215_);
if (v___y_1217_ == 0)
{
lean_object* v___x_1218_; lean_object* v___y_1219_; uint8_t v___y_1220_; 
lean_dec(v___y_1216_);
lean_inc(v_a_1211_);
v___x_1218_ = l_Lean_Linter_List_bitVecWidths(v_a_1211_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v___x_1218_, v___x_1210_, v___y_1205_, v___y_1206_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
lean_dec(v___x_1218_);
if (v___y_1220_ == 0)
{
lean_object* v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; 
lean_dec(v___y_1219_);
v___x_1221_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0));
v___x_1222_ = ((size_t)1ULL);
v___x_1223_ = lean_usize_add(v_i_1203_, v___x_1222_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13(v_as_1201_, v_sz_1202_, v___x_1223_, v___x_1221_, v___y_1205_, v___y_1206_);
}
else
{
uint8_t v_tag_1226_; 
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___y_1219_, v_tag_1226_};
return _res;
}
}
else
{
uint8_t v_tag_1227_; 
v_tag_1227_ = 1;
struct lean_results_1 _res = {v___y_1216_, v_tag_1227_};
return _res;
}
}
else
{
uint8_t v_tag_1228_; 
v_tag_1228_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1228_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10___boxed(lean_object* v_as_1229_, lean_object* v_sz_1230_, lean_object* v_i_1231_, lean_object* v_b_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
size_t v_sz_boxed_1236_; size_t v_i_boxed_1237_; lean_object* v_res_1238_; 
v_sz_boxed_1236_ = lean_unbox_usize(v_sz_1230_);
lean_dec(v_sz_1230_);
v_i_boxed_1237_ = lean_unbox_usize(v_i_1231_);
lean_dec(v_i_1231_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10(v_as_1229_, v_sz_boxed_1236_, v_i_boxed_1237_, v_b_1232_, v___y_1233_, v___y_1234_);
v_res_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1238_, 0, _res.v0);
}
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec_ref(v_as_1229_);
return v_res_1238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7(lean_object* v_init_1239_, lean_object* v_n_1240_, lean_object* v_b_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_){
_start:
{
if (lean_ptr_tag(v_n_1240_) == 0)
{
lean_object* v_cs_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; size_t v_sz_1248_; size_t v___x_1249_; lean_object* v___y_1250_; uint8_t v___y_1251_; 
v_cs_1245_ = lean_ctor_get(v_n_1240_, 0);
v___x_1246_ = lean_box(0);
v___x_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1247_, 0, v___x_1246_);
lean_ctor_set(v___x_1247_, 1, v_b_1241_);
v_sz_1248_ = lean_array_size(v_cs_1245_);
v___x_1249_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9(v_init_1239_, v_cs_1245_, v_sz_1248_, v___x_1249_, v___x_1247_, v___y_1242_, v___y_1243_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
if (v___y_1251_ == 0)
{
lean_object* v_fst_1252_; 
v_fst_1252_ = lean_ctor_get(v___y_1250_, 0);
if (!lean_is_scalar(v_fst_1252_))
{
lean_object* v_val_1256_; uint8_t v_tag_1257_; 
lean_inc_ref(v_fst_1252_);
lean_dec(v___y_1250_);
v_val_1256_ = lean_ctor_get(v_fst_1252_, 0);
lean_inc(v_val_1256_);
lean_dec_ref_known(v_fst_1252_, 1);
v_tag_1257_ = 0;
struct lean_results_1 _res = {v_val_1256_, v_tag_1257_};
return _res;
}
else
{
lean_object* v_snd_1253_; lean_object* v___x_1254_; uint8_t v_tag_1255_; 
v_snd_1253_ = lean_ctor_get(v___y_1250_, 1);
lean_inc(v_snd_1253_);
lean_dec(v___y_1250_);
v___x_1254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1254_, 0, v_snd_1253_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v___x_1254_, v_tag_1255_};
return _res;
}
}
else
{
uint8_t v_tag_1258_; 
v_tag_1258_ = 1;
struct lean_results_1 _res = {v___y_1250_, v_tag_1258_};
return _res;
}
}
else
{
lean_object* v_vs_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; size_t v_sz_1262_; size_t v___x_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
v_vs_1259_ = lean_ctor_get(v_n_1240_, 0);
v___x_1260_ = lean_box(0);
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1260_);
lean_ctor_set(v___x_1261_, 1, v_b_1241_);
v_sz_1262_ = lean_array_size(v_vs_1259_);
v___x_1263_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10(v_vs_1259_, v_sz_1262_, v___x_1263_, v___x_1261_, v___y_1242_, v___y_1243_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
lean_object* v_fst_1266_; 
v_fst_1266_ = lean_ctor_get(v___y_1264_, 0);
if (!lean_is_scalar(v_fst_1266_))
{
lean_object* v_val_1270_; uint8_t v_tag_1271_; 
lean_inc_ref(v_fst_1266_);
lean_dec(v___y_1264_);
v_val_1270_ = lean_ctor_get(v_fst_1266_, 0);
lean_inc(v_val_1270_);
lean_dec_ref_known(v_fst_1266_, 1);
v_tag_1271_ = 0;
struct lean_results_1 _res = {v_val_1270_, v_tag_1271_};
return _res;
}
else
{
lean_object* v_snd_1267_; lean_object* v___x_1268_; uint8_t v_tag_1269_; 
v_snd_1267_ = lean_ctor_get(v___y_1264_, 1);
lean_inc(v_snd_1267_);
lean_dec(v___y_1264_);
v___x_1268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1268_, 0, v_snd_1267_);
v_tag_1269_ = 0;
struct lean_results_1 _res = {v___x_1268_, v_tag_1269_};
return _res;
}
}
else
{
uint8_t v_tag_1272_; 
v_tag_1272_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1272_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9(lean_object* v_init_1273_, lean_object* v_as_1274_, size_t v_sz_1275_, size_t v_i_1276_, lean_object* v_b_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_){
_start:
{
uint8_t v___x_1281_; 
v___x_1281_ = lean_usize_dec_lt(v_i_1276_, v_sz_1275_);
if (v___x_1281_ == 0)
{
uint8_t v_tag_1282_; 
v_tag_1282_ = 0;
struct lean_results_1 _res = {v_b_1277_, v_tag_1282_};
return _res;
}
else
{
lean_object* v_snd_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1305_; 
v_snd_1283_ = lean_ctor_get(v_b_1277_, 1);
v_isSharedCheck_1305_ = !lean_is_exclusive(v_b_1277_);
if (v_isSharedCheck_1305_ == 0)
{
lean_object* v_unused_1306_; 
v_unused_1306_ = lean_ctor_get(v_b_1277_, 0);
lean_dec(v_unused_1306_);
v___x_1285_ = v_b_1277_;
v_isShared_1286_ = v_isSharedCheck_1305_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_snd_1283_);
lean_dec(v_b_1277_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1305_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1287_; lean_object* v_a_1288_; lean_object* v___y_1289_; uint8_t v___y_1290_; 
v___x_1287_ = lean_box(0);
v_a_1288_ = lean_array_uget_borrowed(v_as_1274_, v_i_1276_);
lean_inc(v_snd_1283_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7(v_init_1273_, v_a_1288_, v_snd_1283_, v___y_1278_, v___y_1279_);
v___y_1289_ = _res.v0;
v___y_1290_ = _res.v1;
}
if (v___y_1290_ == 0)
{
if (lean_obj_tag(v___y_1289_) == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1291_, 0, v___y_1289_);
if (v_isShared_1286_ == 0)
{
lean_ctor_set(v___x_1285_, 0, v___x_1291_);
v___x_1293_ = v___x_1285_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1291_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v_snd_1283_);
v___x_1293_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
uint8_t v_tag_1294_; 
v_tag_1294_ = 0;
struct lean_results_1 _res = {v___x_1293_, v_tag_1294_};
return _res;
}
}
else
{
lean_object* v_a_1296_; lean_object* v___x_1298_; 
lean_dec(v_snd_1283_);
v_a_1296_ = lean_ctor_get(v___y_1289_, 0);
lean_inc(v_a_1296_);
lean_dec_ref_known(v___y_1289_, 1);
if (v_isShared_1286_ == 0)
{
lean_ctor_set(v___x_1285_, 1, v_a_1296_);
lean_ctor_set(v___x_1285_, 0, v___x_1287_);
v___x_1298_ = v___x_1285_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1303_; 
v_reuseFailAlloc_1303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1303_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1303_, 1, v_a_1296_);
v___x_1298_ = v_reuseFailAlloc_1303_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
size_t v___x_1299_; size_t v___x_1300_; 
v___x_1299_ = ((size_t)1ULL);
v___x_1300_ = lean_usize_add(v_i_1276_, v___x_1299_);
v_i_1276_ = v___x_1300_;
v_b_1277_ = v___x_1298_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1304_; 
lean_del_object(v___x_1285_);
lean_dec(v_snd_1283_);
v_tag_1304_ = 1;
struct lean_results_1 _res = {v___y_1289_, v_tag_1304_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9___boxed(lean_object* v_init_1307_, lean_object* v_as_1308_, lean_object* v_sz_1309_, lean_object* v_i_1310_, lean_object* v_b_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
size_t v_sz_boxed_1315_; size_t v_i_boxed_1316_; lean_object* v_res_1317_; 
v_sz_boxed_1315_ = lean_unbox_usize(v_sz_1309_);
lean_dec(v_sz_1309_);
v_i_boxed_1316_ = lean_unbox_usize(v_i_1310_);
lean_dec(v_i_1310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__9(v_init_1307_, v_as_1308_, v_sz_boxed_1315_, v_i_boxed_1316_, v_b_1311_, v___y_1312_, v___y_1313_);
v_res_1317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1317_, 0, _res.v0);
}
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec_ref(v_as_1308_);
return v_res_1317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7___boxed(lean_object* v_init_1318_, lean_object* v_n_1319_, lean_object* v_b_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7(v_init_1318_, v_n_1319_, v_b_1320_, v___y_1321_, v___y_1322_);
v_res_1324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1324_, 0, _res.v0);
}
lean_dec(v___y_1322_);
lean_dec_ref(v___y_1321_);
lean_dec_ref(v_n_1319_);
return v_res_1324_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12(lean_object* v_as_1328_, size_t v_sz_1329_, size_t v_i_1330_, lean_object* v_b_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
uint8_t v___x_1335_; 
v___x_1335_ = lean_usize_dec_lt(v_i_1330_, v_sz_1329_);
if (v___x_1335_ == 0)
{
uint8_t v_tag_1336_; 
v_tag_1336_ = 0;
struct lean_results_1 _res = {v_b_1331_, v_tag_1336_};
return _res;
}
else
{
lean_object* v___x_1337_; lean_object* v_a_1338_; lean_object* v___x_1339_; lean_object* v___y_1340_; uint8_t v___y_1341_; 
lean_dec_ref(v_b_1331_);
v___x_1337_ = lean_box(0);
v_a_1338_ = lean_array_uget_borrowed(v_as_1328_, v_i_1330_);
lean_inc(v_a_1338_);
v___x_1339_ = l_Lean_Linter_List_numericalIndices(v_a_1338_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v___x_1339_, v___x_1337_, v___y_1332_, v___y_1333_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
lean_dec(v___x_1339_);
if (v___y_1341_ == 0)
{
lean_object* v___x_1342_; lean_object* v___y_1343_; uint8_t v___y_1344_; 
lean_dec(v___y_1340_);
lean_inc(v_a_1338_);
v___x_1342_ = l_Lean_Linter_List_numericalWidths(v_a_1338_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v___x_1342_, v___x_1337_, v___y_1332_, v___y_1333_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
lean_dec(v___x_1342_);
if (v___y_1344_ == 0)
{
lean_object* v___x_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; 
lean_dec(v___y_1343_);
lean_inc(v_a_1338_);
v___x_1345_ = l_Lean_Linter_List_bitVecWidths(v_a_1338_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v___x_1345_, v___x_1337_, v___y_1332_, v___y_1333_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
lean_dec(v___x_1345_);
if (v___y_1347_ == 0)
{
lean_object* v___x_1348_; size_t v___x_1349_; size_t v___x_1350_; 
lean_dec(v___y_1346_);
v___x_1348_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0));
v___x_1349_ = ((size_t)1ULL);
v___x_1350_ = lean_usize_add(v_i_1330_, v___x_1349_);
v_i_1330_ = v___x_1350_;
v_b_1331_ = v___x_1348_;
goto _start;
}
else
{
uint8_t v_tag_1353_; 
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1346_, v_tag_1353_};
return _res;
}
}
else
{
uint8_t v_tag_1354_; 
v_tag_1354_ = 1;
struct lean_results_1 _res = {v___y_1343_, v_tag_1354_};
return _res;
}
}
else
{
uint8_t v_tag_1355_; 
v_tag_1355_ = 1;
struct lean_results_1 _res = {v___y_1340_, v_tag_1355_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___boxed(lean_object* v_as_1356_, lean_object* v_sz_1357_, lean_object* v_i_1358_, lean_object* v_b_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_){
_start:
{
size_t v_sz_boxed_1363_; size_t v_i_boxed_1364_; lean_object* v_res_1365_; 
v_sz_boxed_1363_ = lean_unbox_usize(v_sz_1357_);
lean_dec(v_sz_1357_);
v_i_boxed_1364_ = lean_unbox_usize(v_i_1358_);
lean_dec(v_i_1358_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12(v_as_1356_, v_sz_boxed_1363_, v_i_boxed_1364_, v_b_1359_, v___y_1360_, v___y_1361_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec_ref(v_as_1356_);
return v_res_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8(lean_object* v_as_1366_, size_t v_sz_1367_, size_t v_i_1368_, lean_object* v_b_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
uint8_t v___x_1373_; 
v___x_1373_ = lean_usize_dec_lt(v_i_1368_, v_sz_1367_);
if (v___x_1373_ == 0)
{
uint8_t v_tag_1374_; 
v_tag_1374_ = 0;
struct lean_results_1 _res = {v_b_1369_, v_tag_1374_};
return _res;
}
else
{
lean_object* v___x_1375_; lean_object* v_a_1376_; lean_object* v___x_1377_; lean_object* v___y_1378_; uint8_t v___y_1379_; 
lean_dec_ref(v_b_1369_);
v___x_1375_ = lean_box(0);
v_a_1376_ = lean_array_uget_borrowed(v_as_1366_, v_i_1368_);
lean_inc(v_a_1376_);
v___x_1377_ = l_Lean_Linter_List_numericalIndices(v_a_1376_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v___x_1377_, v___x_1375_, v___y_1370_, v___y_1371_);
v___y_1378_ = _res.v0;
v___y_1379_ = _res.v1;
}
lean_dec(v___x_1377_);
if (v___y_1379_ == 0)
{
lean_object* v___x_1380_; lean_object* v___y_1381_; uint8_t v___y_1382_; 
lean_dec(v___y_1378_);
lean_inc(v_a_1376_);
v___x_1380_ = l_Lean_Linter_List_numericalWidths(v_a_1376_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v___x_1380_, v___x_1375_, v___y_1370_, v___y_1371_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
lean_dec(v___x_1380_);
if (v___y_1382_ == 0)
{
lean_object* v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
lean_dec(v___y_1381_);
lean_inc(v_a_1376_);
v___x_1383_ = l_Lean_Linter_List_bitVecWidths(v_a_1376_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v___x_1383_, v___x_1375_, v___y_1370_, v___y_1371_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
lean_dec(v___x_1383_);
if (v___y_1385_ == 0)
{
lean_object* v___x_1386_; size_t v___x_1387_; size_t v___x_1388_; 
lean_dec(v___y_1384_);
v___x_1386_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0));
v___x_1387_ = ((size_t)1ULL);
v___x_1388_ = lean_usize_add(v_i_1368_, v___x_1387_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12(v_as_1366_, v_sz_1367_, v___x_1388_, v___x_1386_, v___y_1370_, v___y_1371_);
}
else
{
uint8_t v_tag_1391_; 
v_tag_1391_ = 1;
struct lean_results_1 _res = {v___y_1384_, v_tag_1391_};
return _res;
}
}
else
{
uint8_t v_tag_1392_; 
v_tag_1392_ = 1;
struct lean_results_1 _res = {v___y_1381_, v_tag_1392_};
return _res;
}
}
else
{
uint8_t v_tag_1393_; 
v_tag_1393_ = 1;
struct lean_results_1 _res = {v___y_1378_, v_tag_1393_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8___boxed(lean_object* v_as_1394_, lean_object* v_sz_1395_, lean_object* v_i_1396_, lean_object* v_b_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_){
_start:
{
size_t v_sz_boxed_1401_; size_t v_i_boxed_1402_; lean_object* v_res_1403_; 
v_sz_boxed_1401_ = lean_unbox_usize(v_sz_1395_);
lean_dec(v_sz_1395_);
v_i_boxed_1402_ = lean_unbox_usize(v_i_1396_);
lean_dec(v_i_1396_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8(v_as_1394_, v_sz_boxed_1401_, v_i_boxed_1402_, v_b_1397_, v___y_1398_, v___y_1399_);
v_res_1403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1403_, 0, _res.v0);
}
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
lean_dec_ref(v_as_1394_);
return v_res_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6(lean_object* v_t_1404_, lean_object* v_init_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_root_1409_; lean_object* v_tail_1410_; lean_object* v___y_1411_; uint8_t v___y_1412_; 
v_root_1409_ = lean_ctor_get(v_t_1404_, 0);
v_tail_1410_ = lean_ctor_get(v_t_1404_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7(v_init_1405_, v_root_1409_, v_init_1405_, v___y_1406_, v___y_1407_);
v___y_1411_ = _res.v0;
v___y_1412_ = _res.v1;
}
if (v___y_1412_ == 0)
{
if (lean_obj_tag(v___y_1411_) == 0)
{
lean_object* v_a_1413_; uint8_t v_tag_1414_; 
v_a_1413_ = lean_ctor_get(v___y_1411_, 0);
lean_inc(v_a_1413_);
lean_dec_ref_known(v___y_1411_, 1);
v_tag_1414_ = 0;
struct lean_results_1 _res = {v_a_1413_, v_tag_1414_};
return _res;
}
else
{
lean_object* v_a_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; size_t v_sz_1418_; size_t v___x_1419_; lean_object* v___y_1420_; uint8_t v___y_1421_; 
v_a_1415_ = lean_ctor_get(v___y_1411_, 0);
lean_inc(v_a_1415_);
lean_dec_ref_known(v___y_1411_, 1);
v___x_1416_ = lean_box(0);
v___x_1417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1417_, 0, v___x_1416_);
lean_ctor_set(v___x_1417_, 1, v_a_1415_);
v_sz_1418_ = lean_array_size(v_tail_1410_);
v___x_1419_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8(v_tail_1410_, v_sz_1418_, v___x_1419_, v___x_1417_, v___y_1406_, v___y_1407_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
if (v___y_1421_ == 0)
{
lean_object* v_fst_1422_; 
v_fst_1422_ = lean_ctor_get(v___y_1420_, 0);
if (!lean_is_scalar(v_fst_1422_))
{
lean_object* v_val_1425_; uint8_t v_tag_1426_; 
lean_inc_ref(v_fst_1422_);
lean_dec(v___y_1420_);
v_val_1425_ = lean_ctor_get(v_fst_1422_, 0);
lean_inc(v_val_1425_);
lean_dec_ref_known(v_fst_1422_, 1);
v_tag_1426_ = 0;
struct lean_results_1 _res = {v_val_1425_, v_tag_1426_};
return _res;
}
else
{
lean_object* v_snd_1423_; uint8_t v_tag_1424_; 
v_snd_1423_ = lean_ctor_get(v___y_1420_, 1);
lean_inc(v_snd_1423_);
lean_dec(v___y_1420_);
v_tag_1424_ = 0;
struct lean_results_1 _res = {v_snd_1423_, v_tag_1424_};
return _res;
}
}
else
{
uint8_t v_tag_1427_; 
v_tag_1427_ = 1;
struct lean_results_1 _res = {v___y_1420_, v_tag_1427_};
return _res;
}
}
}
else
{
uint8_t v_tag_1428_; 
v_tag_1428_ = 1;
struct lean_results_1 _res = {v___y_1411_, v_tag_1428_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6___boxed(lean_object* v_t_1429_, lean_object* v_init_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_){
_start:
{
lean_object* v_res_1434_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6(v_t_1429_, v_init_1430_, v___y_1431_, v___y_1432_);
v_res_1434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1434_, 0, _res.v0);
}
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec_ref(v_t_1429_);
return v_res_1434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_indexLinter___lam__0(lean_object* v_stx_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v_scopes_1444_; lean_object* v___x_1445_; lean_object* v_opts_1446_; lean_object* v___x_1447_; lean_object* v_name_1448_; lean_object* v_map_1449_; lean_object* v___x_1450_; 
v___x_1439_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_1440_ = lean_st_ref_get(v___y_1437_);
v_scopes_1444_ = lean_ctor_get(v___x_1440_, 2);
lean_inc(v_scopes_1444_);
lean_dec(v___x_1440_);
v___x_1445_ = l_List_head_x21___redArg(v___x_1439_, v_scopes_1444_);
lean_dec(v_scopes_1444_);
v_opts_1446_ = lean_ctor_get(v___x_1445_, 1);
lean_inc_ref(v_opts_1446_);
lean_dec(v___x_1445_);
v___x_1447_ = l_Lean_Linter_List_linter_indexVariables;
v_name_1448_ = lean_ctor_get(v___x_1447_, 0);
v_map_1449_ = lean_ctor_get(v_opts_1446_, 0);
lean_inc(v_map_1449_);
lean_dec_ref(v_opts_1446_);
v___x_1450_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1449_, v_name_1448_);
lean_dec(v_map_1449_);
if (!lean_is_scalar(v___x_1450_))
{
lean_object* v_val_1451_; 
v_val_1451_ = lean_ctor_get(v___x_1450_, 0);
lean_inc(v_val_1451_);
lean_dec_ref_known(v___x_1450_, 1);
if (lean_obj_tag(v_val_1451_) == 1)
{
uint8_t v_v_1452_; 
v_v_1452_ = lean_ctor_get_uint8(v_val_1451_, 0);
lean_dec_ref_known(v_val_1451_, 0);
if (v_v_1452_ == 0)
{
goto v___jp_1441_;
}
else
{
lean_object* v___x_1453_; lean_object* v_messages_1454_; uint8_t v___x_1455_; 
v___x_1453_ = lean_st_ref_get(v___y_1437_);
v_messages_1454_ = lean_ctor_get(v___x_1453_, 1);
lean_inc_ref(v_messages_1454_);
lean_dec(v___x_1453_);
v___x_1455_ = l_Lean_MessageLog_hasErrors(v_messages_1454_);
lean_dec_ref(v_messages_1454_);
if (v___x_1455_ == 0)
{
lean_object* v___x_1456_; lean_object* v_infoState_1457_; uint8_t v_enabled_1458_; 
v___x_1456_ = lean_st_ref_get(v___y_1437_);
v_infoState_1457_ = lean_ctor_get(v___x_1456_, 8);
lean_inc_ref(v_infoState_1457_);
lean_dec(v___x_1456_);
v_enabled_1458_ = lean_ctor_get_uint8(v_infoState_1457_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1457_);
if (v_enabled_1458_ == 0)
{
lean_object* v___x_1459_; uint8_t v_tag_1460_; 
v___x_1459_ = lean_box(0);
v_tag_1460_ = 0;
struct lean_results_1 _res = {v___x_1459_, v_tag_1460_};
return _res;
}
else
{
lean_object* v___y_1461_; uint8_t v___y_1462_; lean_object* v___x_1463_; lean_object* v___y_1464_; uint8_t v___y_1465_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(v___y_1437_);
v___y_1461_ = _res.v0;
v___y_1462_ = _res.v1;
}
v___x_1463_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6(v___y_1461_, v___x_1463_, v___y_1436_, v___y_1437_);
v___y_1464_ = _res.v0;
v___y_1465_ = _res.v1;
}
lean_dec(v___y_1461_);
if (v___y_1465_ == 0)
{
uint8_t v_tag_1466_; 
lean_dec(v___y_1464_);
v_tag_1466_ = 0;
struct lean_results_1 _res = {v___x_1463_, v_tag_1466_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1464_, v___y_1465_};
return _res;
}
}
}
else
{
lean_object* v___x_1467_; uint8_t v_tag_1468_; 
v___x_1467_ = lean_box(0);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1468_};
return _res;
}
}
}
else
{
lean_dec(v_val_1451_);
goto v___jp_1441_;
}
}
else
{
goto v___jp_1441_;
}
v___jp_1441_:
{
lean_object* v___x_1442_; uint8_t v_tag_1443_; 
v___x_1442_ = lean_box(0);
v_tag_1443_ = 0;
struct lean_results_1 _res = {v___x_1442_, v_tag_1443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_indexLinter___lam__0___boxed(lean_object* v_stx_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_){
_start:
{
lean_object* v_res_1473_; 
{
struct lean_results_1 _res = l_Lean_Linter_List_indexLinter___lam__0(v_stx_1469_, v___y_1470_, v___y_1471_);
v_res_1473_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1473_, 0, _res.v0);
}
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v_stx_1469_);
return v_res_1473_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3(lean_object* v_as_1487_, lean_object* v_as_x27_1488_, lean_object* v_b_1489_, lean_object* v_a_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___redArg(v_as_x27_1488_, v_b_1489_, v___y_1491_, v___y_1492_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3___boxed(lean_object* v_as_1496_, lean_object* v_as_x27_1497_, lean_object* v_b_1498_, lean_object* v_a_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_){
_start:
{
lean_object* v_res_1503_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__3(v_as_1496_, v_as_x27_1497_, v_b_1498_, v_a_1499_, v___y_1500_, v___y_1501_);
v_res_1503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1503_, 0, _res.v0);
}
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec(v_as_x27_1497_);
lean_dec(v_as_1496_);
return v_res_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4(lean_object* v_as_1504_, lean_object* v_as_x27_1505_, lean_object* v_b_1506_, lean_object* v_a_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___redArg(v_as_x27_1505_, v_b_1506_, v___y_1508_, v___y_1509_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4___boxed(lean_object* v_as_1513_, lean_object* v_as_x27_1514_, lean_object* v_b_1515_, lean_object* v_a_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
lean_object* v_res_1520_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__4(v_as_1513_, v_as_x27_1514_, v_b_1515_, v_a_1516_, v___y_1517_, v___y_1518_);
v_res_1520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1520_, 0, _res.v0);
}
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
lean_dec(v_as_x27_1514_);
lean_dec(v_as_1513_);
return v_res_1520_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5(lean_object* v_as_1521_, lean_object* v_as_x27_1522_, lean_object* v_b_1523_, lean_object* v_a_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___redArg(v_as_x27_1522_, v_b_1523_, v___y_1525_, v___y_1526_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5___boxed(lean_object* v_as_1530_, lean_object* v_as_x27_1531_, lean_object* v_b_1532_, lean_object* v_a_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_indexLinter_spec__5(v_as_1530_, v_as_x27_1531_, v_b_1532_, v_a_1533_, v___y_1534_, v___y_1535_);
v_res_1537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1537_, 0, _res.v0);
}
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v_as_x27_1531_);
lean_dec(v_as_1530_);
return v_res_1537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8(lean_object* v_msgData_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
return l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___redArg(v_msgData_1538_, v___y_1540_);
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8___boxed(lean_object* v_msgData_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2_spec__2_spec__3_spec__8(v_msgData_1544_, v___y_1545_, v___y_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v___y_1546_);
lean_dec_ref(v___y_1545_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = ((lean_object*)(l_Lean_Linter_List_indexLinter));
return l_Lean_Elab_Command_addLinter(v___x_1550_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2____boxed(lean_object* v_a_1553_){
_start:
{
lean_object* v_res_1554_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2_();
v_res_1554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1554_, 0, _res.v0);
}
return v_res_1554_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(lean_object* v_e_1613_, lean_object* v___y_1614_){
_start:
{
uint8_t v___x_1616_; 
v___x_1616_ = l_Lean_Expr_hasMVar(v_e_1613_);
if (v___x_1616_ == 0)
{
uint8_t v_tag_1617_; 
v_tag_1617_ = 0;
struct lean_results_1 _res = {v_e_1613_, v_tag_1617_};
return _res;
}
else
{
lean_object* v___x_1618_; lean_object* v_mctx_1619_; lean_object* v___x_1620_; lean_object* v_fst_1621_; lean_object* v_snd_1622_; lean_object* v___x_1623_; lean_object* v_cache_1624_; lean_object* v_zetaDeltaFVarIds_1625_; lean_object* v_postponed_1626_; lean_object* v_diag_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1636_; 
v___x_1618_ = lean_st_ref_get(v___y_1614_);
v_mctx_1619_ = lean_ctor_get(v___x_1618_, 0);
lean_inc_ref(v_mctx_1619_);
lean_dec(v___x_1618_);
v___x_1620_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1613_, v_mctx_1619_);
v_fst_1621_ = lean_ctor_get(v___x_1620_, 0);
lean_inc(v_fst_1621_);
v_snd_1622_ = lean_ctor_get(v___x_1620_, 1);
lean_inc(v_snd_1622_);
lean_dec_ref(v___x_1620_);
v___x_1623_ = lean_st_ref_take(v___y_1614_);
v_cache_1624_ = lean_ctor_get(v___x_1623_, 1);
v_zetaDeltaFVarIds_1625_ = lean_ctor_get(v___x_1623_, 2);
v_postponed_1626_ = lean_ctor_get(v___x_1623_, 3);
v_diag_1627_ = lean_ctor_get(v___x_1623_, 4);
v_isSharedCheck_1636_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1636_ == 0)
{
lean_object* v_unused_1637_; 
v_unused_1637_ = lean_ctor_get(v___x_1623_, 0);
lean_dec(v_unused_1637_);
v___x_1629_ = v___x_1623_;
v_isShared_1630_ = v_isSharedCheck_1636_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_diag_1627_);
lean_inc(v_postponed_1626_);
lean_inc(v_zetaDeltaFVarIds_1625_);
lean_inc(v_cache_1624_);
lean_dec(v___x_1623_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1636_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
lean_object* v___x_1632_; 
if (v_isShared_1630_ == 0)
{
lean_ctor_set(v___x_1629_, 0, v_snd_1622_);
v___x_1632_ = v___x_1629_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_snd_1622_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_cache_1624_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_zetaDeltaFVarIds_1625_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_postponed_1626_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_diag_1627_);
v___x_1632_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1633_; uint8_t v_tag_1634_; 
v___x_1633_ = lean_st_ref_put(v___y_1614_, v___x_1632_);
v_tag_1634_ = 0;
struct lean_results_1 _res = {v_fst_1621_, v_tag_1634_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg___boxed(lean_object* v_e_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v_res_1641_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(v_e_1638_, v___y_1639_);
v_res_1641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1641_, 0, _res.v0);
}
lean_dec(v___y_1639_);
return v_res_1641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0(lean_object* v_e_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(v_e_1642_, v___y_1644_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___boxed(lean_object* v_e_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_){
_start:
{
lean_object* v_res_1656_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0(v_e_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
return v_res_1656_;
}
}
static lean_object* _init_l_Lean_Linter_List_binders___lam__0___closed__2(void){
_start:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; 
v___x_1660_ = lean_box(0);
v___x_1661_ = ((lean_object*)(l_Lean_Linter_List_binders___lam__0___closed__1));
v___x_1662_ = l_Lean_Expr_const___override(v___x_1661_, v___x_1660_);
return v___x_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders___lam__0(lean_object* v_expr_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
lean_object* v___y_1669_; uint8_t v___y_1670_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_1665_, v___y_1667_);
v___y_1669_ = _res.v0;
v___y_1670_ = _res.v1;
}
if (v___y_1670_ == 0)
{
lean_object* v___x_1671_; 
v___x_1671_ = lean_infer_type(v_expr_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_);
if (lean_ptr_tag(v___x_1671_) == 0)
{
lean_object* v_a_1672_; 
lean_dec(v___y_1669_);
v_a_1672_ = lean_ctor_get(v___x_1671_, 0);
lean_inc(v_a_1672_);
lean_dec_ref_known(v___x_1671_, 1);
return l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(v_a_1672_, v___y_1665_);
}
else
{
lean_object* v_a_1675_; uint8_t v___x_1676_; 
v_a_1675_ = lean_ctor_get(v___x_1671_, 0);
v___x_1676_ = l_Lean_Exception_isInterrupt(v_a_1675_);
if (v___x_1676_ == 0)
{
uint8_t v___x_1677_; 
lean_inc(v_a_1675_);
v___x_1677_ = l_Lean_Exception_isRuntime(v_a_1675_);
if (v___x_1677_ == 0)
{
lean_object* v___y_1678_; uint8_t v___y_1679_; 
lean_dec_ref_known(v___x_1671_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1669_, v___y_1665_, v___y_1667_);
v___y_1678_ = _res.v0;
v___y_1679_ = _res.v1;
}
if (v___y_1679_ == 0)
{
lean_object* v___x_1680_; 
lean_dec(v___y_1678_);
v___x_1680_ = lean_obj_once(&l_Lean_Linter_List_binders___lam__0___closed__2, &l_Lean_Linter_List_binders___lam__0___closed__2_once, _init_l_Lean_Linter_List_binders___lam__0___closed__2);
return l_Lean_instantiateMVars___at___00Lean_Linter_List_binders_spec__0___redArg(v___x_1680_, v___y_1665_);
}
else
{
uint8_t v_tag_1683_; 
v_tag_1683_ = 1;
struct lean_results_1 _res = {v___y_1678_, v_tag_1683_};
return _res;
}
}
else
{
lean_dec(v___y_1669_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1671_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1671_);
lean_dec_ref(v___x_1671_);
return _res;
}
}
else
{
lean_dec(v___y_1669_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1671_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1671_);
lean_dec_ref(v___x_1671_);
return _res;
}
}
}
else
{
uint8_t v_tag_1684_; 
lean_dec_ref(v_expr_1663_);
v_tag_1684_ = 1;
struct lean_results_1 _res = {v___y_1669_, v_tag_1684_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___lam__0___boxed(lean_object* v_expr_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_){
_start:
{
lean_object* v_res_1691_; 
{
struct lean_results_1 _res = l_Lean_Linter_List_binders___lam__0(v_expr_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_);
v_res_1691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1691_, 0, _res.v0);
}
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1688_);
lean_dec(v___y_1687_);
lean_dec_ref(v___y_1686_);
return v_res_1691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders___lam__1(lean_object* v_p_1692_, lean_object* v_ctx_1693_, lean_object* v_ti_1694_){
_start:
{
uint8_t v_isBinder_1696_; 
v_isBinder_1696_ = lean_ctor_get_uint8(v_ti_1694_, sizeof(void*)*4);
if (v_isBinder_1696_ == 0)
{
lean_object* v___x_1697_; uint8_t v_tag_1698_; 
lean_dec_ref(v_ti_1694_);
lean_dec_ref(v_ctx_1693_);
lean_dec_ref(v_p_1692_);
v___x_1697_ = lean_box(0);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v___x_1697_, v_tag_1698_};
return _res;
}
else
{
lean_object* v_toElabInfo_1699_; lean_object* v_lctx_1700_; lean_object* v_expr_1701_; lean_object* v___f_1702_; lean_object* v___y_1703_; uint8_t v___y_1704_; 
v_toElabInfo_1699_ = lean_ctor_get(v_ti_1694_, 0);
lean_inc_ref(v_toElabInfo_1699_);
v_lctx_1700_ = lean_ctor_get(v_ti_1694_, 1);
lean_inc_ref_n(v_lctx_1700_, 2);
v_expr_1701_ = lean_ctor_get(v_ti_1694_, 3);
lean_inc_ref_n(v_expr_1701_, 2);
lean_dec_ref(v_ti_1694_);
v___f_1702_ = lean_alloc_closure((void*)(l_Lean_Linter_List_binders___lam__0___boxed), 6, 1);
lean_closure_set(v___f_1702_, 0, v_expr_1701_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_1693_, v_lctx_1700_, v___f_1702_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
lean_object* v___x_1705_; lean_object* v___x_1706_; uint8_t v___x_1707_; 
v___x_1705_ = l_Lean_Expr_cleanupAnnotations(v___y_1703_);
v___x_1706_ = lean_apply_1(v_p_1692_, v___x_1705_);
v___x_1707_ = lean_unbox(v___x_1706_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; uint8_t v_tag_1709_; 
lean_dec(v___y_1703_);
lean_dec_ref(v_expr_1701_);
lean_dec_ref(v_lctx_1700_);
lean_dec_ref(v_toElabInfo_1699_);
v___x_1708_ = lean_box(0);
v_tag_1709_ = 0;
struct lean_results_1 _res = {v___x_1708_, v_tag_1709_};
return _res;
}
else
{
if (lean_ptr_tag(v_expr_1701_) == 1)
{
lean_object* v_fvarId_1710_; lean_object* v___x_1711_; 
v_fvarId_1710_ = lean_ctor_get(v_expr_1701_, 0);
lean_inc(v_fvarId_1710_);
lean_dec_ref_known(v_expr_1701_, 1);
v___x_1711_ = lean_local_ctx_find(v_lctx_1700_, v_fvarId_1710_);
lean_dec(v_fvarId_1710_);
lean_dec_ref(v_lctx_1700_);
if (!lean_is_scalar(v___x_1711_))
{
lean_object* v_val_1714_; lean_object* v___x_1716_; uint8_t v_isShared_1717_; uint8_t v_isSharedCheck_1733_; 
v_val_1714_ = lean_ctor_get(v___x_1711_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v___x_1711_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1716_ = v___x_1711_;
v_isShared_1717_ = v_isSharedCheck_1733_;
goto v_resetjp_1715_;
}
else
{
lean_inc(v_val_1714_);
lean_dec(v___x_1711_);
v___x_1716_ = lean_box(0);
v_isShared_1717_ = v_isSharedCheck_1733_;
goto v_resetjp_1715_;
}
v_resetjp_1715_:
{
lean_object* v_stx_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1731_; 
v_stx_1718_ = lean_ctor_get(v_toElabInfo_1699_, 1);
v_isSharedCheck_1731_ = !lean_is_exclusive(v_toElabInfo_1699_);
if (v_isSharedCheck_1731_ == 0)
{
lean_object* v_unused_1732_; 
v_unused_1732_ = lean_ctor_get(v_toElabInfo_1699_, 0);
lean_dec(v_unused_1732_);
v___x_1720_ = v_toElabInfo_1699_;
v_isShared_1721_ = v_isSharedCheck_1731_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_stx_1718_);
lean_dec(v_toElabInfo_1699_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1731_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v___x_1722_; lean_object* v___x_1724_; 
v___x_1722_ = l_Lean_LocalDecl_userName(v_val_1714_);
lean_dec(v_val_1714_);
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 1, v___y_1703_);
lean_ctor_set(v___x_1720_, 0, v___x_1722_);
v___x_1724_ = v___x_1720_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1730_; 
v_reuseFailAlloc_1730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1730_, 0, v___x_1722_);
lean_ctor_set(v_reuseFailAlloc_1730_, 1, v___y_1703_);
v___x_1724_ = v_reuseFailAlloc_1730_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1725_, 0, v_stx_1718_);
lean_ctor_set(v___x_1725_, 1, v___x_1724_);
if (v_isShared_1717_ == 0)
{
lean_ctor_set(v___x_1716_, 0, v___x_1725_);
v___x_1727_ = v___x_1716_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
uint8_t v_tag_1728_; 
v_tag_1728_ = 0;
struct lean_results_1 _res = {v___x_1727_, v_tag_1728_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1712_; uint8_t v_tag_1713_; 
lean_dec(v___y_1703_);
lean_dec_ref(v_toElabInfo_1699_);
v___x_1712_ = lean_box(0);
v_tag_1713_ = 0;
struct lean_results_1 _res = {v___x_1712_, v_tag_1713_};
return _res;
}
}
else
{
lean_object* v___x_1734_; uint8_t v_tag_1735_; 
lean_dec(v___y_1703_);
lean_dec_ref(v_expr_1701_);
lean_dec_ref(v_lctx_1700_);
lean_dec_ref(v_toElabInfo_1699_);
v___x_1734_ = lean_box(0);
v_tag_1735_ = 0;
struct lean_results_1 _res = {v___x_1734_, v_tag_1735_};
return _res;
}
}
}
else
{
uint8_t v_tag_1736_; 
lean_dec_ref(v_expr_1701_);
lean_dec_ref(v_lctx_1700_);
lean_dec_ref(v_toElabInfo_1699_);
lean_dec_ref(v_p_1692_);
v_tag_1736_ = 1;
struct lean_results_1 _res = {v___y_1703_, v_tag_1736_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___lam__1___boxed(lean_object* v_p_1737_, lean_object* v_ctx_1738_, lean_object* v_ti_1739_, lean_object* v___y_1740_){
_start:
{
lean_object* v_res_1741_; 
{
struct lean_results_1 _res = l_Lean_Linter_List_binders___lam__1(v_p_1737_, v_ctx_1738_, v_ti_1739_);
v_res_1741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1741_, 0, _res.v0);
}
return v_res_1741_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1742_; 
v___x_1742_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_1742_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_f_1743_, lean_object* v___x_1744_, lean_object* v_x_1745_, lean_object* v_x_1746_){
_start:
{
if (lean_ptr_tag(v_x_1745_) == 0)
{
lean_object* v_cs_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v_cs_1748_ = lean_ctor_get(v_x_1745_, 0);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = lean_array_get_size(v_cs_1748_);
v___x_1751_ = lean_nat_dec_lt(v___x_1749_, v___x_1750_);
if (v___x_1751_ == 0)
{
uint8_t v_tag_1752_; 
lean_dec(v___x_1744_);
lean_dec_ref(v_f_1743_);
v_tag_1752_ = 0;
struct lean_results_1 _res = {v_x_1746_, v_tag_1752_};
return _res;
}
else
{
size_t v___x_1753_; size_t v___x_1754_; 
v___x_1753_ = ((size_t)0ULL);
v___x_1754_ = lean_usize_of_nat(v___x_1750_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_f_1743_, v___x_1744_, v_cs_1748_, v___x_1753_, v___x_1754_, v_x_1746_);
}
}
else
{
lean_object* v_vs_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; uint8_t v___x_1760_; 
v_vs_1757_ = lean_ctor_get(v_x_1745_, 0);
v___x_1758_ = lean_unsigned_to_nat(0u);
v___x_1759_ = lean_array_get_size(v_vs_1757_);
v___x_1760_ = lean_nat_dec_lt(v___x_1758_, v___x_1759_);
if (v___x_1760_ == 0)
{
uint8_t v_tag_1761_; 
lean_dec(v___x_1744_);
lean_dec_ref(v_f_1743_);
v_tag_1761_ = 0;
struct lean_results_1 _res = {v_x_1746_, v_tag_1761_};
return _res;
}
else
{
size_t v___x_1762_; size_t v___x_1763_; 
v___x_1762_ = ((size_t)0ULL);
v___x_1763_ = lean_usize_of_nat(v___x_1759_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1743_, v___x_1744_, v_vs_1757_, v___x_1762_, v___x_1763_, v_x_1746_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_f_1766_, lean_object* v___x_1767_, lean_object* v_as_1768_, size_t v_i_1769_, size_t v_stop_1770_, lean_object* v_b_1771_){
_start:
{
uint8_t v___x_1773_; 
v___x_1773_ = lean_usize_dec_eq(v_i_1769_, v_stop_1770_);
if (v___x_1773_ == 0)
{
lean_object* v___x_1774_; lean_object* v___y_1775_; uint8_t v___y_1776_; 
v___x_1774_ = lean_array_uget_borrowed(v_as_1768_, v_i_1769_);
lean_inc(v___x_1767_);
lean_inc_ref(v_f_1766_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1766_, v___x_1767_, v___x_1774_, v_b_1771_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
if (v___y_1776_ == 0)
{
size_t v___x_1777_; size_t v___x_1778_; 
v___x_1777_ = ((size_t)1ULL);
v___x_1778_ = lean_usize_add(v_i_1769_, v___x_1777_);
v_i_1769_ = v___x_1778_;
v_b_1771_ = v___y_1775_;
goto _start;
}
else
{
lean_dec(v___x_1767_);
lean_dec_ref(v_f_1766_);
struct lean_results_1 _res = {v___y_1775_, v___y_1776_};
return _res;
}
}
else
{
uint8_t v_tag_1781_; 
lean_dec(v___x_1767_);
lean_dec_ref(v_f_1766_);
v_tag_1781_ = 0;
struct lean_results_1 _res = {v_b_1771_, v_tag_1781_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_f_1782_, lean_object* v___x_1783_, lean_object* v_x_1784_, size_t v_x_1785_, size_t v_x_1786_, lean_object* v_x_1787_){
_start:
{
if (lean_ptr_tag(v_x_1784_) == 0)
{
lean_object* v_cs_1789_; lean_object* v___x_1790_; size_t v___x_1791_; lean_object* v_j_1792_; lean_object* v___x_1793_; size_t v___x_1794_; size_t v___x_1795_; size_t v___x_1796_; size_t v___x_1797_; size_t v___x_1798_; size_t v___x_1799_; lean_object* v___y_1800_; uint8_t v___y_1801_; 
v_cs_1789_ = lean_ctor_get(v_x_1784_, 0);
v___x_1790_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___closed__0);
v___x_1791_ = lean_usize_shift_right(v_x_1785_, v_x_1786_);
v_j_1792_ = lean_usize_to_nat(v___x_1791_);
v___x_1793_ = lean_array_get_borrowed(v___x_1790_, v_cs_1789_, v_j_1792_);
v___x_1794_ = ((size_t)1ULL);
v___x_1795_ = lean_usize_shift_left(v___x_1794_, v_x_1786_);
v___x_1796_ = lean_usize_sub(v___x_1795_, v___x_1794_);
v___x_1797_ = lean_usize_land(v_x_1785_, v___x_1796_);
v___x_1798_ = ((size_t)5ULL);
v___x_1799_ = lean_usize_sub(v_x_1786_, v___x_1798_);
lean_inc(v___x_1783_);
lean_inc_ref(v_f_1782_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_f_1782_, v___x_1783_, v___x_1793_, v___x_1797_, v___x_1799_, v_x_1787_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; uint8_t v___x_1805_; 
v___x_1802_ = lean_unsigned_to_nat(1u);
v___x_1803_ = lean_nat_add(v_j_1792_, v___x_1802_);
lean_dec(v_j_1792_);
v___x_1804_ = lean_array_get_size(v_cs_1789_);
v___x_1805_ = lean_nat_dec_lt(v___x_1803_, v___x_1804_);
if (v___x_1805_ == 0)
{
lean_dec(v___x_1803_);
lean_dec(v___x_1783_);
lean_dec_ref(v_f_1782_);
struct lean_results_1 _res = {v___y_1800_, v___y_1801_};
return _res;
}
else
{
size_t v___x_1806_; size_t v___x_1807_; 
v___x_1806_ = lean_usize_of_nat(v___x_1803_);
lean_dec(v___x_1803_);
v___x_1807_ = lean_usize_of_nat(v___x_1804_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_f_1782_, v___x_1783_, v_cs_1789_, v___x_1806_, v___x_1807_, v___y_1800_);
}
}
else
{
lean_dec(v_j_1792_);
lean_dec(v___x_1783_);
lean_dec_ref(v_f_1782_);
struct lean_results_1 _res = {v___y_1800_, v___y_1801_};
return _res;
}
}
else
{
lean_object* v_vs_1810_; lean_object* v___x_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; 
v_vs_1810_ = lean_ctor_get(v_x_1784_, 0);
v___x_1811_ = lean_usize_to_nat(v_x_1785_);
v___x_1812_ = lean_array_get_size(v_vs_1810_);
v___x_1813_ = lean_nat_dec_lt(v___x_1811_, v___x_1812_);
if (v___x_1813_ == 0)
{
uint8_t v_tag_1814_; 
lean_dec(v___x_1811_);
lean_dec(v___x_1783_);
lean_dec_ref(v_f_1782_);
v_tag_1814_ = 0;
struct lean_results_1 _res = {v_x_1787_, v_tag_1814_};
return _res;
}
else
{
size_t v___x_1815_; size_t v___x_1816_; 
v___x_1815_ = lean_usize_of_nat(v___x_1811_);
lean_dec(v___x_1811_);
v___x_1816_ = lean_usize_of_nat(v___x_1812_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1782_, v___x_1783_, v_vs_1810_, v___x_1815_, v___x_1816_, v_x_1787_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg(lean_object* v_f_1819_, lean_object* v___x_1820_, lean_object* v_t_1821_, lean_object* v_init_1822_, lean_object* v_start_1823_){
_start:
{
lean_object* v___x_1825_; uint8_t v___x_1826_; 
v___x_1825_ = lean_unsigned_to_nat(0u);
v___x_1826_ = lean_nat_dec_eq(v_start_1823_, v___x_1825_);
if (v___x_1826_ == 0)
{
lean_object* v_root_1827_; lean_object* v_tail_1828_; size_t v_shift_1829_; lean_object* v_tailOff_1830_; uint8_t v___x_1831_; 
v_root_1827_ = lean_ctor_get(v_t_1821_, 0);
v_tail_1828_ = lean_ctor_get(v_t_1821_, 1);
v_shift_1829_ = lean_ctor_get_usize(v_t_1821_, 4);
v_tailOff_1830_ = lean_ctor_get(v_t_1821_, 3);
v___x_1831_ = lean_nat_dec_le(v_tailOff_1830_, v_start_1823_);
if (v___x_1831_ == 0)
{
size_t v___x_1832_; lean_object* v___y_1833_; uint8_t v___y_1834_; 
v___x_1832_ = lean_usize_of_nat(v_start_1823_);
lean_inc(v___x_1820_);
lean_inc_ref(v_f_1819_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_f_1819_, v___x_1820_, v_root_1827_, v___x_1832_, v_shift_1829_, v_init_1822_);
v___y_1833_ = _res.v0;
v___y_1834_ = _res.v1;
}
if (v___y_1834_ == 0)
{
lean_object* v___x_1835_; uint8_t v___x_1836_; 
v___x_1835_ = lean_array_get_size(v_tail_1828_);
v___x_1836_ = lean_nat_dec_lt(v___x_1825_, v___x_1835_);
if (v___x_1836_ == 0)
{
lean_dec(v___x_1820_);
lean_dec_ref(v_f_1819_);
struct lean_results_1 _res = {v___y_1833_, v___y_1834_};
return _res;
}
else
{
size_t v___x_1837_; size_t v___x_1838_; 
v___x_1837_ = ((size_t)0ULL);
v___x_1838_ = lean_usize_of_nat(v___x_1835_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1819_, v___x_1820_, v_tail_1828_, v___x_1837_, v___x_1838_, v___y_1833_);
}
}
else
{
lean_dec(v___x_1820_);
lean_dec_ref(v_f_1819_);
struct lean_results_1 _res = {v___y_1833_, v___y_1834_};
return _res;
}
}
else
{
lean_object* v___x_1841_; lean_object* v___x_1842_; uint8_t v___x_1843_; 
v___x_1841_ = lean_nat_sub(v_start_1823_, v_tailOff_1830_);
v___x_1842_ = lean_array_get_size(v_tail_1828_);
v___x_1843_ = lean_nat_dec_lt(v___x_1841_, v___x_1842_);
if (v___x_1843_ == 0)
{
uint8_t v_tag_1844_; 
lean_dec(v___x_1841_);
lean_dec(v___x_1820_);
lean_dec_ref(v_f_1819_);
v_tag_1844_ = 0;
struct lean_results_1 _res = {v_init_1822_, v_tag_1844_};
return _res;
}
else
{
size_t v___x_1845_; size_t v___x_1846_; 
v___x_1845_ = lean_usize_of_nat(v___x_1841_);
lean_dec(v___x_1841_);
v___x_1846_ = lean_usize_of_nat(v___x_1842_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1819_, v___x_1820_, v_tail_1828_, v___x_1845_, v___x_1846_, v_init_1822_);
}
}
}
else
{
lean_object* v_root_1849_; lean_object* v_tail_1850_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
v_root_1849_ = lean_ctor_get(v_t_1821_, 0);
v_tail_1850_ = lean_ctor_get(v_t_1821_, 1);
lean_inc(v___x_1820_);
lean_inc_ref(v_f_1819_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1819_, v___x_1820_, v_root_1849_, v_init_1822_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
if (v___y_1852_ == 0)
{
lean_object* v___x_1853_; uint8_t v___x_1854_; 
v___x_1853_ = lean_array_get_size(v_tail_1850_);
v___x_1854_ = lean_nat_dec_lt(v___x_1825_, v___x_1853_);
if (v___x_1854_ == 0)
{
lean_dec(v___x_1820_);
lean_dec_ref(v_f_1819_);
struct lean_results_1 _res = {v___y_1851_, v___y_1852_};
return _res;
}
else
{
size_t v___x_1855_; size_t v___x_1856_; 
v___x_1855_ = ((size_t)0ULL);
v___x_1856_ = lean_usize_of_nat(v___x_1853_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1819_, v___x_1820_, v_tail_1850_, v___x_1855_, v___x_1856_, v___y_1851_);
}
}
else
{
lean_dec(v___x_1820_);
lean_dec_ref(v_f_1819_);
struct lean_results_1 _res = {v___y_1851_, v___y_1852_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(lean_object* v_f_1859_, lean_object* v_ctx_x3f_1860_, lean_object* v_a_1861_, lean_object* v_x_1862_){
_start:
{
switch(lean_ptr_tag(v_x_1862_))
{
case 0:
{
lean_object* v_i_1864_; lean_object* v_t_1865_; lean_object* v___x_1866_; 
v_i_1864_ = lean_ctor_get(v_x_1862_, 0);
lean_inc_ref(v_i_1864_);
v_t_1865_ = lean_ctor_get(v_x_1862_, 1);
lean_inc_ref(v_t_1865_);
lean_dec_ref_known(v_x_1862_, 2);
v___x_1866_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1864_, v_ctx_x3f_1860_);
v_ctx_x3f_1860_ = v___x_1866_;
v_x_1862_ = v_t_1865_;
goto _start;
}
case 1:
{
lean_object* v_i_1869_; lean_object* v_children_1870_; lean_object* v_a_1872_; 
v_i_1869_ = lean_ctor_get(v_x_1862_, 0);
lean_inc_ref(v_i_1869_);
v_children_1870_ = lean_ctor_get(v_x_1862_, 1);
lean_inc_ref(v_children_1870_);
lean_dec_ref_known(v_x_1862_, 2);
if (!lean_is_scalar(v_ctx_x3f_1860_))
{
lean_object* v_val_1877_; lean_object* v___x_1878_; 
v_val_1877_ = lean_ctor_get(v_ctx_x3f_1860_, 0);
lean_inc_ref(v_f_1859_);
lean_inc_ref(v_i_1869_);
lean_inc(v_val_1877_);
v___x_1878_ = lean_apply_4(v_f_1859_, v_val_1877_, v_i_1869_, v_a_1861_, lean_box(0));
if (lean_ptr_tag(v___x_1878_) == 0)
{
lean_object* v_a_1879_; 
v_a_1879_ = lean_ctor_get(v___x_1878_, 0);
lean_inc(v_a_1879_);
lean_dec_ref_known(v___x_1878_, 1);
v_a_1872_ = v_a_1879_;
goto v___jp_1871_;
}
else
{
lean_dec_ref_known(v_ctx_x3f_1860_, 1);
lean_dec_ref(v_children_1870_);
lean_dec_ref(v_i_1869_);
lean_dec_ref(v_f_1859_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1878_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1878_);
lean_dec_ref(v___x_1878_);
return _res;
}
}
else
{
v_a_1872_ = v_a_1861_;
goto v___jp_1871_;
}
v___jp_1871_:
{
lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___y_1875_; uint8_t v___y_1876_; 
v___x_1873_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_1860_, v_i_1869_);
lean_dec_ref(v_i_1869_);
v___x_1874_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg(v_f_1859_, v___x_1873_, v_children_1870_, v_a_1872_, v___x_1874_);
v___y_1875_ = _res.v0;
v___y_1876_ = _res.v1;
}
lean_dec_ref(v_children_1870_);
struct lean_results_1 _res = {v___y_1875_, v___y_1876_};
return _res;
}
}
case 2:
{
uint8_t v_tag_1880_; 
lean_dec_ref_known(v_x_1862_, 1);
lean_dec(v_ctx_x3f_1860_);
lean_dec_ref(v_f_1859_);
v_tag_1880_ = 0;
struct lean_results_1 _res = {v_a_1861_, v_tag_1880_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_f_1881_, lean_object* v___x_1882_, lean_object* v_as_1883_, size_t v_i_1884_, size_t v_stop_1885_, lean_object* v_b_1886_){
_start:
{
uint8_t v___x_1888_; 
v___x_1888_ = lean_usize_dec_eq(v_i_1884_, v_stop_1885_);
if (v___x_1888_ == 0)
{
lean_object* v___x_1889_; lean_object* v___y_1890_; uint8_t v___y_1891_; 
v___x_1889_ = lean_array_uget_borrowed(v_as_1883_, v_i_1884_);
lean_inc(v___x_1889_);
lean_inc(v___x_1882_);
lean_inc_ref(v_f_1881_);
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(v_f_1881_, v___x_1882_, v_b_1886_, v___x_1889_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
if (v___y_1891_ == 0)
{
size_t v___x_1892_; size_t v___x_1893_; 
v___x_1892_ = ((size_t)1ULL);
v___x_1893_ = lean_usize_add(v_i_1884_, v___x_1892_);
v_i_1884_ = v___x_1893_;
v_b_1886_ = v___y_1890_;
goto _start;
}
else
{
lean_dec(v___x_1882_);
lean_dec_ref(v_f_1881_);
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
}
else
{
uint8_t v_tag_1896_; 
lean_dec(v___x_1882_);
lean_dec_ref(v_f_1881_);
v_tag_1896_ = 0;
struct lean_results_1 _res = {v_b_1886_, v_tag_1896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_1897_, lean_object* v___x_1898_, lean_object* v_as_1899_, lean_object* v_i_1900_, lean_object* v_stop_1901_, lean_object* v_b_1902_, lean_object* v___y_1903_){
_start:
{
size_t v_i_boxed_1904_; size_t v_stop_boxed_1905_; lean_object* v_res_1906_; 
v_i_boxed_1904_ = lean_unbox_usize(v_i_1900_);
lean_dec(v_i_1900_);
v_stop_boxed_1905_ = lean_unbox_usize(v_stop_1901_);
lean_dec(v_stop_1901_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1897_, v___x_1898_, v_as_1899_, v_i_boxed_1904_, v_stop_boxed_1905_, v_b_1902_);
v_res_1906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1906_, 0, _res.v0);
}
lean_dec_ref(v_as_1899_);
return v_res_1906_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_f_1907_, lean_object* v___x_1908_, lean_object* v_as_1909_, lean_object* v_i_1910_, lean_object* v_stop_1911_, lean_object* v_b_1912_, lean_object* v___y_1913_){
_start:
{
size_t v_i_boxed_1914_; size_t v_stop_boxed_1915_; lean_object* v_res_1916_; 
v_i_boxed_1914_ = lean_unbox_usize(v_i_1910_);
lean_dec(v_i_1910_);
v_stop_boxed_1915_ = lean_unbox_usize(v_stop_1911_);
lean_dec(v_stop_1911_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_f_1907_, v___x_1908_, v_as_1909_, v_i_boxed_1914_, v_stop_boxed_1915_, v_b_1912_);
v_res_1916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1916_, 0, _res.v0);
}
lean_dec_ref(v_as_1909_);
return v_res_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_f_1917_, lean_object* v_ctx_x3f_1918_, lean_object* v_a_1919_, lean_object* v_x_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_res_1922_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(v_f_1917_, v_ctx_x3f_1918_, v_a_1919_, v_x_1920_);
v_res_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1922_, 0, _res.v0);
}
return v_res_1922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_f_1923_, lean_object* v___x_1924_, lean_object* v_x_1925_, lean_object* v_x_1926_, lean_object* v___y_1927_){
_start:
{
lean_object* v_res_1928_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1923_, v___x_1924_, v_x_1925_, v_x_1926_);
v_res_1928_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1928_, 0, _res.v0);
}
lean_dec_ref(v_x_1925_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_f_1929_, lean_object* v___x_1930_, lean_object* v_x_1931_, lean_object* v_x_1932_, lean_object* v_x_1933_, lean_object* v_x_1934_, lean_object* v___y_1935_){
_start:
{
size_t v_x_1981__boxed_1936_; size_t v_x_1982__boxed_1937_; lean_object* v_res_1938_; 
v_x_1981__boxed_1936_ = lean_unbox_usize(v_x_1932_);
lean_dec(v_x_1932_);
v_x_1982__boxed_1937_ = lean_unbox_usize(v_x_1933_);
lean_dec(v_x_1933_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_f_1929_, v___x_1930_, v_x_1931_, v_x_1981__boxed_1936_, v_x_1982__boxed_1937_, v_x_1934_);
v_res_1938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1938_, 0, _res.v0);
}
lean_dec_ref(v_x_1931_);
return v_res_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_1939_, lean_object* v___x_1940_, lean_object* v_t_1941_, lean_object* v_init_1942_, lean_object* v_start_1943_, lean_object* v___y_1944_){
_start:
{
lean_object* v_res_1945_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg(v_f_1939_, v___x_1940_, v_t_1941_, v_init_1942_, v_start_1943_);
v_res_1945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1945_, 0, _res.v0);
}
lean_dec(v_start_1943_);
lean_dec_ref(v_t_1941_);
return v_res_1945_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg(lean_object* v_f_1946_, lean_object* v_init_1947_, lean_object* v_x_1948_){
_start:
{
lean_object* v___x_1950_; 
v___x_1950_ = lean_box(0);
return l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(v_f_1946_, v___x_1950_, v_init_1947_, v_x_1948_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg___boxed(lean_object* v_f_1953_, lean_object* v_init_1954_, lean_object* v_x_1955_, lean_object* v___y_1956_){
_start:
{
lean_object* v_res_1957_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg(v_f_1953_, v_init_1954_, v_x_1955_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
return v_res_1957_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0(lean_object* v_f_1958_, lean_object* v_ctx_1959_, lean_object* v_info_1960_, lean_object* v_result_1961_){
_start:
{
if (lean_ptr_tag(v_info_1960_) == 1)
{
lean_object* v_i_1963_; lean_object* v___x_1964_; 
v_i_1963_ = lean_ctor_get(v_info_1960_, 0);
lean_inc_ref(v_i_1963_);
lean_dec_ref_known(v_info_1960_, 1);
v___x_1964_ = lean_apply_3(v_f_1958_, v_ctx_1959_, v_i_1963_, lean_box(0));
if (lean_ptr_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_a_1965_);
lean_dec_ref_known(v___x_1964_, 1);
if (!lean_is_scalar(v_a_1965_))
{
lean_object* v_val_1967_; lean_object* v___x_1968_; uint8_t v_tag_1969_; 
v_val_1967_ = lean_ctor_get(v_a_1965_, 0);
lean_inc(v_val_1967_);
lean_dec_ref_known(v_a_1965_, 1);
v___x_1968_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_val_1967_);
lean_ctor_set(v___x_1968_, 1, v_result_1961_);
v_tag_1969_ = 0;
struct lean_results_1 _res = {v___x_1968_, v_tag_1969_};
return _res;
}
else
{
uint8_t v_tag_1966_; 
v_tag_1966_ = 0;
struct lean_results_1 _res = {v_result_1961_, v_tag_1966_};
return _res;
}
}
else
{
lean_object* v_a_1970_; uint8_t v_tag_1971_; 
lean_dec(v_result_1961_);
v_a_1970_ = lean_ctor_get(v___x_1964_, 0);
lean_inc(v_a_1970_);
lean_dec_ref_known(v___x_1964_, 1);
v_tag_1971_ = 1;
struct lean_results_1 _res = {v_a_1970_, v_tag_1971_};
return _res;
}
}
else
{
uint8_t v_tag_1972_; 
lean_dec_ref(v_info_1960_);
lean_dec_ref(v_ctx_1959_);
lean_dec_ref(v_f_1958_);
v_tag_1972_ = 0;
struct lean_results_1 _res = {v_result_1961_, v_tag_1972_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0___boxed(lean_object* v_f_1973_, lean_object* v_ctx_1974_, lean_object* v_info_1975_, lean_object* v_result_1976_, lean_object* v___y_1977_){
_start:
{
lean_object* v_res_1978_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0(v_f_1973_, v_ctx_1974_, v_info_1975_, v_result_1976_);
v_res_1978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1978_, 0, _res.v0);
}
return v_res_1978_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg(lean_object* v_t_1979_, lean_object* v_f_1980_){
_start:
{
lean_object* v___f_1982_; lean_object* v___x_1983_; 
v___f_1982_ = lean_alloc_closure((void*)(l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___lam__0___boxed), 5, 1);
lean_closure_set(v___f_1982_, 0, v_f_1980_);
v___x_1983_ = lean_box(0);
return l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg(v___f_1982_, v___x_1983_, v_t_1979_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg___boxed(lean_object* v_t_1986_, lean_object* v_f_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg(v_t_1986_, v_f_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
return v_res_1989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_binders(lean_object* v_t_1990_, lean_object* v_p_1991_){
_start:
{
lean_object* v___f_1993_; 
v___f_1993_ = lean_alloc_closure((void*)(l_Lean_Linter_List_binders___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1993_, 0, v_p_1991_);
return l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg(v_t_1990_, v___f_1993_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_binders___boxed(lean_object* v_t_1996_, lean_object* v_p_1997_, lean_object* v_a_1998_){
_start:
{
lean_object* v_res_1999_; 
{
struct lean_results_1 _res = l_Lean_Linter_List_binders(v_t_1996_, v_p_1997_);
v_res_1999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1999_, 0, _res.v0);
}
return v_res_1999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1(lean_object* v_00_u03b1_2000_, lean_object* v_t_2001_, lean_object* v_f_2002_){
_start:
{
return l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___redArg(v_t_2001_, v_f_2002_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1___boxed(lean_object* v_00_u03b1_2006_, lean_object* v_t_2007_, lean_object* v_f_2008_, lean_object* v___y_2009_){
_start:
{
lean_object* v_res_2010_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1(v_00_u03b1_2006_, v_t_2007_, v_f_2008_);
v_res_2010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2010_, 0, _res.v0);
}
return v_res_2010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1(lean_object* v_00_u03b1_2011_, lean_object* v_f_2012_, lean_object* v_init_2013_, lean_object* v_x_2014_){
_start:
{
return l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___redArg(v_f_2012_, v_init_2013_, v_x_2014_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1___boxed(lean_object* v_00_u03b1_2018_, lean_object* v_f_2019_, lean_object* v_init_2020_, lean_object* v_x_2021_, lean_object* v___y_2022_){
_start:
{
lean_object* v_res_2023_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1(v_00_u03b1_2018_, v_f_2019_, v_init_2020_, v_x_2021_);
v_res_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2023_, 0, _res.v0);
}
return v_res_2023_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2(lean_object* v_00_u03b1_2024_, lean_object* v_f_2025_, lean_object* v_ctx_x3f_2026_, lean_object* v_a_2027_, lean_object* v_x_2028_){
_start:
{
return l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___redArg(v_f_2025_, v_ctx_x3f_2026_, v_a_2027_, v_x_2028_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2032_, lean_object* v_f_2033_, lean_object* v_ctx_x3f_2034_, lean_object* v_a_2035_, lean_object* v_x_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2(v_00_u03b1_2032_, v_f_2033_, v_ctx_x3f_2034_, v_a_2035_, v_x_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
return v_res_2038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_2039_, lean_object* v_f_2040_, lean_object* v___x_2041_, lean_object* v_t_2042_, lean_object* v_init_2043_, lean_object* v_start_2044_){
_start:
{
return l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___redArg(v_f_2040_, v___x_2041_, v_t_2042_, v_init_2043_, v_start_2044_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_2048_, lean_object* v_f_2049_, lean_object* v___x_2050_, lean_object* v_t_2051_, lean_object* v_init_2052_, lean_object* v_start_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3(v_00_u03b1_2048_, v_f_2049_, v___x_2050_, v_t_2051_, v_init_2052_, v_start_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v_start_2053_);
lean_dec_ref(v_t_2051_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b1_2056_, lean_object* v_f_2057_, lean_object* v___x_2058_, lean_object* v_x_2059_, size_t v_x_2060_, size_t v_x_2061_, lean_object* v_x_2062_){
_start:
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___redArg(v_f_2057_, v___x_2058_, v_x_2059_, v_x_2060_, v_x_2061_, v_x_2062_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b1_2066_, lean_object* v_f_2067_, lean_object* v___x_2068_, lean_object* v_x_2069_, lean_object* v_x_2070_, lean_object* v_x_2071_, lean_object* v_x_2072_, lean_object* v___y_2073_){
_start:
{
size_t v_x_2304__boxed_2074_; size_t v_x_2305__boxed_2075_; lean_object* v_res_2076_; 
v_x_2304__boxed_2074_ = lean_unbox_usize(v_x_2070_);
lean_dec(v_x_2070_);
v_x_2305__boxed_2075_ = lean_unbox_usize(v_x_2071_);
lean_dec(v_x_2071_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4(v_00_u03b1_2066_, v_f_2067_, v___x_2068_, v_x_2069_, v_x_2304__boxed_2074_, v_x_2305__boxed_2075_, v_x_2072_);
v_res_2076_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2076_, 0, _res.v0);
}
lean_dec_ref(v_x_2069_);
return v_res_2076_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_2077_, lean_object* v_f_2078_, lean_object* v___x_2079_, lean_object* v_as_2080_, size_t v_i_2081_, size_t v_stop_2082_, lean_object* v_b_2083_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___redArg(v_f_2078_, v___x_2079_, v_as_2080_, v_i_2081_, v_stop_2082_, v_b_2083_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_2087_, lean_object* v_f_2088_, lean_object* v___x_2089_, lean_object* v_as_2090_, lean_object* v_i_2091_, lean_object* v_stop_2092_, lean_object* v_b_2093_, lean_object* v___y_2094_){
_start:
{
size_t v_i_boxed_2095_; size_t v_stop_boxed_2096_; lean_object* v_res_2097_; 
v_i_boxed_2095_ = lean_unbox_usize(v_i_2091_);
lean_dec(v_i_2091_);
v_stop_boxed_2096_ = lean_unbox_usize(v_stop_2092_);
lean_dec(v_stop_2092_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_2087_, v_f_2088_, v___x_2089_, v_as_2090_, v_i_boxed_2095_, v_stop_boxed_2096_, v_b_2093_);
v_res_2097_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2097_, 0, _res.v0);
}
lean_dec_ref(v_as_2090_);
return v_res_2097_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03b1_2098_, lean_object* v_f_2099_, lean_object* v___x_2100_, lean_object* v_x_2101_, lean_object* v_x_2102_){
_start:
{
return l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___redArg(v_f_2099_, v___x_2100_, v_x_2101_, v_x_2102_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b1_2106_, lean_object* v_f_2107_, lean_object* v___x_2108_, lean_object* v_x_2109_, lean_object* v_x_2110_, lean_object* v___y_2111_){
_start:
{
lean_object* v_res_2112_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__6(v_00_u03b1_2106_, v_f_2107_, v___x_2108_, v_x_2109_, v_x_2110_);
v_res_2112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2112_, 0, _res.v0);
}
lean_dec_ref(v_x_2109_);
return v_res_2112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object* v_00_u03b1_2113_, lean_object* v_f_2114_, lean_object* v___x_2115_, lean_object* v_as_2116_, size_t v_i_2117_, size_t v_stop_2118_, lean_object* v_b_2119_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_f_2114_, v___x_2115_, v_as_2116_, v_i_2117_, v_stop_2118_, v_b_2119_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2123_, lean_object* v_f_2124_, lean_object* v___x_2125_, lean_object* v_as_2126_, lean_object* v_i_2127_, lean_object* v_stop_2128_, lean_object* v_b_2129_, lean_object* v___y_2130_){
_start:
{
size_t v_i_boxed_2131_; size_t v_stop_boxed_2132_; lean_object* v_res_2133_; 
v_i_boxed_2131_ = lean_unbox_usize(v_i_2127_);
lean_dec(v_i_2127_);
v_stop_boxed_2132_ = lean_unbox_usize(v_stop_2128_);
lean_dec(v_stop_2128_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00__private_Lean_Elab_InfoTree_Util_0__Lean_Elab_InfoTree_foldInfoM_go___at___00Lean_Elab_InfoTree_foldInfoM___at___00Lean_Elab_InfoTree_collectTermInfoM___at___00Lean_Linter_List_binders_spec__1_spec__1_spec__2_spec__3_spec__4_spec__5(v_00_u03b1_2123_, v_f_2124_, v___x_2125_, v_as_2126_, v_i_boxed_2131_, v_stop_boxed_2132_, v_b_2129_);
v_res_2133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2133_, 0, _res.v0);
}
lean_dec_ref(v_as_2126_);
return v_res_2133_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2135_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__0));
v___x_2136_ = l_Lean_stringToMessageData(v___x_2135_);
return v___x_2136_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(lean_object* v_as_x27_2140_, lean_object* v_b_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
if (!lean_is_scalar(v_as_x27_2140_))
{
lean_object* v_head_2146_; lean_object* v_snd_2147_; lean_object* v_tail_2148_; lean_object* v_fst_2149_; lean_object* v_fst_2150_; lean_object* v_snd_2151_; lean_object* v___x_2152_; 
v_head_2146_ = lean_ctor_get(v_as_x27_2140_, 0);
v_snd_2147_ = lean_ctor_get(v_head_2146_, 1);
v_tail_2148_ = lean_ctor_get(v_as_x27_2140_, 1);
v_fst_2149_ = lean_ctor_get(v_head_2146_, 0);
v_fst_2150_ = lean_ctor_get(v_snd_2147_, 0);
v_snd_2151_ = lean_ctor_get(v_snd_2147_, 1);
v___x_2152_ = lean_box(0);
if (lean_obj_tag(v_fst_2150_) == 1)
{
lean_object* v_str_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; uint8_t v___x_2156_; 
v_str_2153_ = lean_ctor_get(v_fst_2150_, 1);
lean_inc_ref(v_str_2153_);
v___x_2154_ = l_Lean_Linter_List_stripBinderName(v_str_2153_);
v___x_2155_ = ((lean_object*)(l_Lean_Linter_List_allowedArrayNames));
v___x_2156_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_2154_, v___x_2155_);
if (v___x_2156_ == 0)
{
lean_object* v___x_2157_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; uint8_t v___x_2176_; 
v___x_2157_ = l_Lean_Linter_List_linter_listVariables;
v___x_2171_ = l_Lean_Expr_getAppNumArgs(v_snd_2151_);
v___x_2172_ = lean_unsigned_to_nat(1u);
v___x_2173_ = lean_nat_sub(v___x_2171_, v___x_2172_);
lean_dec(v___x_2171_);
v___x_2174_ = l_Lean_Expr_getRevArg_x21(v_snd_2151_, v___x_2173_);
v___x_2175_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3));
v___x_2176_ = l_Lean_Expr_isAppOf(v___x_2174_, v___x_2175_);
if (v___x_2176_ == 0)
{
lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2177_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__4));
v___x_2178_ = l_Lean_Expr_isAppOf(v___x_2174_, v___x_2177_);
lean_dec_ref(v___x_2174_);
if (v___x_2178_ == 0)
{
goto v___jp_2158_;
}
else
{
goto v___jp_2166_;
}
}
else
{
lean_dec_ref(v___x_2174_);
goto v___jp_2166_;
}
v___jp_2158_:
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___y_2162_; uint8_t v___y_2163_; 
v___x_2159_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__1);
v___x_2160_ = l_Lean_stringToMessageData(v___x_2154_);
v___x_2161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2159_);
lean_ctor_set(v___x_2161_, 1, v___x_2160_);
lean_inc(v_fst_2149_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_2157_, v_fst_2149_, v___x_2161_, v___y_2142_, v___y_2143_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
if (v___y_2163_ == 0)
{
lean_dec(v___y_2162_);
v_as_x27_2140_ = v_tail_2148_;
v_b_2141_ = v___x_2152_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2162_, v___y_2163_};
return _res;
}
}
v___jp_2166_:
{
lean_object* v___x_2167_; uint8_t v___x_2168_; 
v___x_2167_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2));
v___x_2168_ = lean_string_dec_eq(v___x_2154_, v___x_2167_);
if (v___x_2168_ == 0)
{
goto v___jp_2158_;
}
else
{
lean_dec_ref(v___x_2154_);
v_as_x27_2140_ = v_tail_2148_;
v_b_2141_ = v___x_2152_;
goto _start;
}
}
}
else
{
lean_dec_ref(v___x_2154_);
v_as_x27_2140_ = v_tail_2148_;
v_b_2141_ = v___x_2152_;
goto _start;
}
}
else
{
v_as_x27_2140_ = v_tail_2148_;
v_b_2141_ = v___x_2152_;
goto _start;
}
}
else
{
uint8_t v_tag_2145_; 
v_tag_2145_ = 0;
struct lean_results_1 _res = {v_b_2141_, v_tag_2145_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___boxed(lean_object* v_as_x27_2183_, lean_object* v_b_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_){
_start:
{
lean_object* v_res_2188_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v_as_x27_2183_, v_b_2184_, v___y_2185_, v___y_2186_);
v_res_2188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2188_, 0, _res.v0);
}
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
lean_dec(v_as_x27_2183_);
return v_res_2188_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2190_; lean_object* v___x_2191_; 
v___x_2190_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__0));
v___x_2191_ = l_Lean_stringToMessageData(v___x_2190_);
return v___x_2191_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(lean_object* v_as_x27_2195_, lean_object* v_b_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
if (!lean_is_scalar(v_as_x27_2195_))
{
lean_object* v_head_2201_; lean_object* v_snd_2202_; lean_object* v_tail_2203_; lean_object* v_fst_2204_; lean_object* v_fst_2205_; lean_object* v_snd_2206_; lean_object* v___x_2207_; 
v_head_2201_ = lean_ctor_get(v_as_x27_2195_, 0);
v_snd_2202_ = lean_ctor_get(v_head_2201_, 1);
v_tail_2203_ = lean_ctor_get(v_as_x27_2195_, 1);
v_fst_2204_ = lean_ctor_get(v_head_2201_, 0);
v_fst_2205_ = lean_ctor_get(v_snd_2202_, 0);
v_snd_2206_ = lean_ctor_get(v_snd_2202_, 1);
v___x_2207_ = lean_box(0);
if (lean_obj_tag(v_fst_2205_) == 1)
{
lean_object* v_str_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; uint8_t v___x_2211_; 
v_str_2208_ = lean_ctor_get(v_fst_2205_, 1);
lean_inc_ref(v_str_2208_);
v___x_2209_ = l_Lean_Linter_List_stripBinderName(v_str_2208_);
v___x_2210_ = ((lean_object*)(l_Lean_Linter_List_allowedListNames));
v___x_2211_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_2209_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; lean_object* v___x_2230_; lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; uint8_t v___x_2235_; 
v___x_2212_ = l_Lean_Linter_List_linter_listVariables;
v___x_2230_ = l_Lean_Expr_getAppNumArgs(v_snd_2206_);
v___x_2231_ = lean_unsigned_to_nat(1u);
v___x_2232_ = lean_nat_sub(v___x_2230_, v___x_2231_);
lean_dec(v___x_2230_);
v___x_2233_ = l_Lean_Expr_getRevArg_x21(v_snd_2206_, v___x_2232_);
v___x_2234_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__3));
v___x_2235_ = l_Lean_Expr_isAppOf(v___x_2233_, v___x_2234_);
if (v___x_2235_ == 0)
{
lean_object* v___x_2236_; uint8_t v___x_2237_; 
v___x_2236_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3));
v___x_2237_ = l_Lean_Expr_isAppOf(v___x_2233_, v___x_2236_);
lean_dec_ref(v___x_2233_);
if (v___x_2237_ == 0)
{
goto v___jp_2213_;
}
else
{
goto v___jp_2221_;
}
}
else
{
lean_dec_ref(v___x_2233_);
goto v___jp_2221_;
}
v___jp_2213_:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2214_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__1);
v___x_2215_ = l_Lean_stringToMessageData(v___x_2209_);
v___x_2216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2214_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
lean_inc(v_fst_2204_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_2212_, v_fst_2204_, v___x_2216_, v___y_2197_, v___y_2198_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_dec(v___y_2217_);
v_as_x27_2195_ = v_tail_2203_;
v_b_2196_ = v___x_2207_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2217_, v___y_2218_};
return _res;
}
}
v___jp_2221_:
{
lean_object* v___x_2222_; uint8_t v___x_2223_; 
v___x_2222_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__2));
v___x_2223_ = lean_string_dec_eq(v___x_2209_, v___x_2222_);
if (v___x_2223_ == 0)
{
lean_object* v___x_2224_; uint8_t v___x_2225_; 
v___x_2224_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2));
v___x_2225_ = lean_string_dec_eq(v___x_2209_, v___x_2224_);
if (v___x_2225_ == 0)
{
goto v___jp_2213_;
}
else
{
lean_dec_ref(v___x_2209_);
v_as_x27_2195_ = v_tail_2203_;
v_b_2196_ = v___x_2207_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_2209_);
v_as_x27_2195_ = v_tail_2203_;
v_b_2196_ = v___x_2207_;
goto _start;
}
}
}
else
{
lean_dec_ref(v___x_2209_);
v_as_x27_2195_ = v_tail_2203_;
v_b_2196_ = v___x_2207_;
goto _start;
}
}
else
{
v_as_x27_2195_ = v_tail_2203_;
v_b_2196_ = v___x_2207_;
goto _start;
}
}
else
{
uint8_t v_tag_2200_; 
v_tag_2200_ = 0;
struct lean_results_1 _res = {v_b_2196_, v_tag_2200_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___boxed(lean_object* v_as_x27_2242_, lean_object* v_b_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_, lean_object* v___y_2246_){
_start:
{
lean_object* v_res_2247_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v_as_x27_2242_, v_b_2243_, v___y_2244_, v___y_2245_);
v_res_2247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2247_, 0, _res.v0);
}
lean_dec(v___y_2245_);
lean_dec_ref(v___y_2244_);
lean_dec(v_as_x27_2242_);
return v_res_2247_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(lean_object* v_a_2248_, lean_object* v_a_2249_){
_start:
{
if (!lean_is_scalar(v_a_2248_))
{
lean_object* v_head_2251_; lean_object* v_snd_2252_; lean_object* v_tail_2253_; lean_object* v___x_2255_; uint8_t v_isShared_2256_; uint8_t v_isSharedCheck_2265_; 
v_head_2251_ = lean_ctor_get(v_a_2248_, 0);
lean_inc(v_head_2251_);
v_snd_2252_ = lean_ctor_get(v_head_2251_, 1);
v_tail_2253_ = lean_ctor_get(v_a_2248_, 1);
v_isSharedCheck_2265_ = !lean_is_exclusive(v_a_2248_);
if (v_isSharedCheck_2265_ == 0)
{
lean_object* v_unused_2266_; 
v_unused_2266_ = lean_ctor_get(v_a_2248_, 0);
lean_dec(v_unused_2266_);
v___x_2255_ = v_a_2248_;
v_isShared_2256_ = v_isSharedCheck_2265_;
goto v_resetjp_2254_;
}
else
{
lean_inc(v_tail_2253_);
lean_dec(v_a_2248_);
v___x_2255_ = lean_box(0);
v_isShared_2256_ = v_isSharedCheck_2265_;
goto v_resetjp_2254_;
}
v_resetjp_2254_:
{
lean_object* v_snd_2257_; lean_object* v___x_2258_; uint8_t v___x_2259_; 
v_snd_2257_ = lean_ctor_get(v_snd_2252_, 1);
v___x_2258_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__3));
v___x_2259_ = l_Lean_Expr_isAppOf(v_snd_2257_, v___x_2258_);
if (v___x_2259_ == 0)
{
lean_del_object(v___x_2255_);
lean_dec(v_head_2251_);
v_a_2248_ = v_tail_2253_;
goto _start;
}
else
{
lean_object* v___x_2262_; 
if (v_isShared_2256_ == 0)
{
lean_ctor_set(v___x_2255_, 1, v_a_2249_);
v___x_2262_ = v___x_2255_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v_head_2251_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_a_2249_);
v___x_2262_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
v_a_2248_ = v_tail_2253_;
v_a_2249_ = v___x_2262_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2250_; 
v___x_2250_ = l_List_reverse___redArg(v_a_2249_);
return v___x_2250_;
}
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0(uint8_t v_v_2267_, lean_object* v_x_2268_){
_start:
{
return v_v_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed(lean_object* v_v_2269_, lean_object* v_x_2270_){
_start:
{
uint8_t v_v_11219__boxed_2271_; uint8_t v_res_2272_; lean_object* v_r_2273_; 
v_v_11219__boxed_2271_ = lean_unbox(v_v_2269_);
v_res_2272_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0(v_v_11219__boxed_2271_, v_x_2270_);
lean_dec_ref(v_x_2270_);
v_r_2273_ = lean_box(v_res_2272_);
return v_r_2273_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(lean_object* v_a_2274_, lean_object* v_a_2275_){
_start:
{
if (!lean_is_scalar(v_a_2274_))
{
lean_object* v_head_2277_; lean_object* v_snd_2278_; lean_object* v_tail_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2291_; 
v_head_2277_ = lean_ctor_get(v_a_2274_, 0);
lean_inc(v_head_2277_);
v_snd_2278_ = lean_ctor_get(v_head_2277_, 1);
v_tail_2279_ = lean_ctor_get(v_a_2274_, 1);
v_isSharedCheck_2291_ = !lean_is_exclusive(v_a_2274_);
if (v_isSharedCheck_2291_ == 0)
{
lean_object* v_unused_2292_; 
v_unused_2292_ = lean_ctor_get(v_a_2274_, 0);
lean_dec(v_unused_2292_);
v___x_2281_ = v_a_2274_;
v_isShared_2282_ = v_isSharedCheck_2291_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_tail_2279_);
lean_dec(v_a_2274_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2291_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v_snd_2283_; lean_object* v___x_2284_; uint8_t v___x_2285_; 
v_snd_2283_ = lean_ctor_get(v_snd_2278_, 1);
v___x_2284_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg___closed__3));
v___x_2285_ = l_Lean_Expr_isAppOf(v_snd_2283_, v___x_2284_);
if (v___x_2285_ == 0)
{
lean_del_object(v___x_2281_);
lean_dec(v_head_2277_);
v_a_2274_ = v_tail_2279_;
goto _start;
}
else
{
lean_object* v___x_2288_; 
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v_a_2275_);
v___x_2288_ = v___x_2281_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v_head_2277_);
lean_ctor_set(v_reuseFailAlloc_2290_, 1, v_a_2275_);
v___x_2288_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
v_a_2274_ = v_tail_2279_;
v_a_2275_ = v___x_2288_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2276_; 
v___x_2276_ = l_List_reverse___redArg(v_a_2275_);
return v___x_2276_;
}
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2294_; lean_object* v___x_2295_; 
v___x_2294_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__0));
v___x_2295_ = l_Lean_stringToMessageData(v___x_2294_);
return v___x_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(lean_object* v_as_x27_2296_, lean_object* v_b_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_){
_start:
{
if (!lean_is_scalar(v_as_x27_2296_))
{
lean_object* v_head_2302_; lean_object* v_snd_2303_; lean_object* v_tail_2304_; lean_object* v_fst_2305_; lean_object* v_fst_2306_; lean_object* v_snd_2307_; lean_object* v___x_2308_; 
v_head_2302_ = lean_ctor_get(v_as_x27_2296_, 0);
v_snd_2303_ = lean_ctor_get(v_head_2302_, 1);
v_tail_2304_ = lean_ctor_get(v_as_x27_2296_, 1);
v_fst_2305_ = lean_ctor_get(v_head_2302_, 0);
v_fst_2306_ = lean_ctor_get(v_snd_2303_, 0);
v_snd_2307_ = lean_ctor_get(v_snd_2303_, 1);
v___x_2308_ = lean_box(0);
if (lean_obj_tag(v_fst_2306_) == 1)
{
lean_object* v_str_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; uint8_t v___x_2312_; 
v_str_2309_ = lean_ctor_get(v_fst_2306_, 1);
lean_inc_ref(v_str_2309_);
v___x_2310_ = l_Lean_Linter_List_stripBinderName(v_str_2309_);
v___x_2311_ = ((lean_object*)(l_Lean_Linter_List_allowedVectorNames));
v___x_2312_ = l_List_elem___at___00Lean_Linter_List_indexLinter_spec__1(v___x_2310_, v___x_2311_);
if (v___x_2312_ == 0)
{
lean_object* v___x_2313_; lean_object* v___x_2322_; lean_object* v___x_2323_; lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; uint8_t v___x_2327_; 
v___x_2313_ = l_Lean_Linter_List_linter_listVariables;
v___x_2322_ = l_Lean_Expr_getAppNumArgs(v_snd_2307_);
v___x_2323_ = lean_unsigned_to_nat(1u);
v___x_2324_ = lean_nat_sub(v___x_2322_, v___x_2323_);
lean_dec(v___x_2322_);
v___x_2325_ = l_Lean_Expr_getRevArg_x21(v_snd_2307_, v___x_2324_);
v___x_2326_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__4));
v___x_2327_ = l_Lean_Expr_isAppOf(v___x_2325_, v___x_2326_);
lean_dec_ref(v___x_2325_);
if (v___x_2327_ == 0)
{
goto v___jp_2314_;
}
else
{
lean_object* v___x_2328_; uint8_t v___x_2329_; 
v___x_2328_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg___closed__2));
v___x_2329_ = lean_string_dec_eq(v___x_2310_, v___x_2328_);
if (v___x_2329_ == 0)
{
goto v___jp_2314_;
}
else
{
lean_dec_ref(v___x_2310_);
v_as_x27_2296_ = v_tail_2304_;
v_b_2297_ = v___x_2308_;
goto _start;
}
}
v___jp_2314_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___y_2318_; uint8_t v___y_2319_; 
v___x_2315_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___closed__1);
v___x_2316_ = l_Lean_stringToMessageData(v___x_2310_);
v___x_2317_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2317_, 0, v___x_2315_);
lean_ctor_set(v___x_2317_, 1, v___x_2316_);
lean_inc(v_fst_2305_);
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Linter_List_indexLinter_spec__2(v___x_2313_, v_fst_2305_, v___x_2317_, v___y_2298_, v___y_2299_);
v___y_2318_ = _res.v0;
v___y_2319_ = _res.v1;
}
if (v___y_2319_ == 0)
{
lean_dec(v___y_2318_);
v_as_x27_2296_ = v_tail_2304_;
v_b_2297_ = v___x_2308_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2318_, v___y_2319_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_2310_);
v_as_x27_2296_ = v_tail_2304_;
v_b_2297_ = v___x_2308_;
goto _start;
}
}
else
{
v_as_x27_2296_ = v_tail_2304_;
v_b_2297_ = v___x_2308_;
goto _start;
}
}
else
{
uint8_t v_tag_2301_; 
v_tag_2301_ = 0;
struct lean_results_1 _res = {v_b_2297_, v_tag_2301_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg___boxed(lean_object* v_as_x27_2336_, lean_object* v_b_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_){
_start:
{
lean_object* v_res_2341_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v_as_x27_2336_, v_b_2337_, v___y_2338_, v___y_2339_);
v_res_2341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2341_, 0, _res.v0);
}
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
lean_dec(v_as_x27_2336_);
return v_res_2341_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(lean_object* v_a_2342_, lean_object* v_a_2343_){
_start:
{
if (!lean_is_scalar(v_a_2342_))
{
lean_object* v_head_2345_; lean_object* v_snd_2346_; lean_object* v_tail_2347_; lean_object* v___x_2349_; uint8_t v_isShared_2350_; uint8_t v_isSharedCheck_2359_; 
v_head_2345_ = lean_ctor_get(v_a_2342_, 0);
lean_inc(v_head_2345_);
v_snd_2346_ = lean_ctor_get(v_head_2345_, 1);
v_tail_2347_ = lean_ctor_get(v_a_2342_, 1);
v_isSharedCheck_2359_ = !lean_is_exclusive(v_a_2342_);
if (v_isSharedCheck_2359_ == 0)
{
lean_object* v_unused_2360_; 
v_unused_2360_ = lean_ctor_get(v_a_2342_, 0);
lean_dec(v_unused_2360_);
v___x_2349_ = v_a_2342_;
v_isShared_2350_ = v_isSharedCheck_2359_;
goto v_resetjp_2348_;
}
else
{
lean_inc(v_tail_2347_);
lean_dec(v_a_2342_);
v___x_2349_ = lean_box(0);
v_isShared_2350_ = v_isSharedCheck_2359_;
goto v_resetjp_2348_;
}
v_resetjp_2348_:
{
lean_object* v_snd_2351_; lean_object* v___x_2352_; uint8_t v___x_2353_; 
v_snd_2351_ = lean_ctor_get(v_snd_2346_, 1);
v___x_2352_ = ((lean_object*)(l_Lean_Linter_List_numericalWidths___lam__1___closed__4));
v___x_2353_ = l_Lean_Expr_isAppOf(v_snd_2351_, v___x_2352_);
if (v___x_2353_ == 0)
{
lean_del_object(v___x_2349_);
lean_dec(v_head_2345_);
v_a_2342_ = v_tail_2347_;
goto _start;
}
else
{
lean_object* v___x_2356_; 
if (v_isShared_2350_ == 0)
{
lean_ctor_set(v___x_2349_, 1, v_a_2343_);
v___x_2356_ = v___x_2349_;
goto v_reusejp_2355_;
}
else
{
lean_object* v_reuseFailAlloc_2358_; 
v_reuseFailAlloc_2358_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2358_, 0, v_head_2345_);
lean_ctor_set(v_reuseFailAlloc_2358_, 1, v_a_2343_);
v___x_2356_ = v_reuseFailAlloc_2358_;
goto v_reusejp_2355_;
}
v_reusejp_2355_:
{
v_a_2342_ = v_tail_2347_;
v_a_2343_ = v___x_2356_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_2344_; 
v___x_2344_ = l_List_reverse___redArg(v_a_2343_);
return v___x_2344_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9(uint8_t v_v_2361_, lean_object* v_as_2362_, size_t v_sz_2363_, size_t v_i_2364_, lean_object* v_b_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_){
_start:
{
uint8_t v___x_2369_; 
v___x_2369_ = lean_usize_dec_lt(v_i_2364_, v_sz_2363_);
if (v___x_2369_ == 0)
{
uint8_t v_tag_2370_; 
v_tag_2370_ = 0;
struct lean_results_1 _res = {v_b_2365_, v_tag_2370_};
return _res;
}
else
{
lean_object* v___x_2371_; lean_object* v___f_2372_; lean_object* v___x_2373_; lean_object* v_a_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; 
lean_dec_ref(v_b_2365_);
v___x_2371_ = lean_box(v_v_2361_);
v___f_2372_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2372_, 0, v___x_2371_);
v___x_2373_ = lean_box(0);
v_a_2374_ = lean_array_uget_borrowed(v_as_2362_, v_i_2364_);
lean_inc(v_a_2374_);
{
struct lean_results_1 _res = l_Lean_Linter_List_binders(v_a_2374_, v___f_2372_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
if (v___y_2376_ == 0)
{
lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___y_2379_; uint8_t v___y_2380_; 
v___x_2377_ = lean_box(0);
lean_inc(v___y_2375_);
v___x_2378_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(v___y_2375_, v___x_2377_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v___x_2378_, v___x_2373_, v___y_2366_, v___y_2367_);
v___y_2379_ = _res.v0;
v___y_2380_ = _res.v1;
}
lean_dec(v___x_2378_);
if (v___y_2380_ == 0)
{
lean_object* v___x_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; 
lean_dec(v___y_2379_);
lean_inc(v___y_2375_);
v___x_2381_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(v___y_2375_, v___x_2377_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v___x_2381_, v___x_2373_, v___y_2366_, v___y_2367_);
v___y_2382_ = _res.v0;
v___y_2383_ = _res.v1;
}
lean_dec(v___x_2381_);
if (v___y_2383_ == 0)
{
lean_object* v___x_2384_; lean_object* v___y_2385_; uint8_t v___y_2386_; 
lean_dec(v___y_2382_);
v___x_2384_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(v___y_2375_, v___x_2377_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v___x_2384_, v___x_2373_, v___y_2366_, v___y_2367_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
lean_dec(v___x_2384_);
if (v___y_2386_ == 0)
{
lean_object* v___x_2387_; size_t v___x_2388_; size_t v___x_2389_; 
lean_dec(v___y_2385_);
v___x_2387_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0));
v___x_2388_ = ((size_t)1ULL);
v___x_2389_ = lean_usize_add(v_i_2364_, v___x_2388_);
v_i_2364_ = v___x_2389_;
v_b_2365_ = v___x_2387_;
goto _start;
}
else
{
uint8_t v_tag_2392_; 
v_tag_2392_ = 1;
struct lean_results_1 _res = {v___y_2385_, v_tag_2392_};
return _res;
}
}
else
{
uint8_t v_tag_2393_; 
lean_dec(v___y_2375_);
v_tag_2393_ = 1;
struct lean_results_1 _res = {v___y_2382_, v_tag_2393_};
return _res;
}
}
else
{
uint8_t v_tag_2394_; 
lean_dec(v___y_2375_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2379_, v_tag_2394_};
return _res;
}
}
else
{
lean_object* v_ref_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; uint8_t v_tag_2400_; 
v_ref_2395_ = lean_ctor_get(v___y_2366_, 7);
v___x_2396_ = lean_io_error_to_string(v___y_2375_);
v___x_2397_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2397_, 0, v___x_2396_);
v___x_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2398_, 0, v___x_2397_);
lean_inc(v_ref_2395_);
v___x_2399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2399_, 0, v_ref_2395_);
lean_ctor_set(v___x_2399_, 1, v___x_2398_);
v_tag_2400_ = 1;
struct lean_results_1 _res = {v___x_2399_, v_tag_2400_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9___boxed(lean_object* v_v_2401_, lean_object* v_as_2402_, lean_object* v_sz_2403_, lean_object* v_i_2404_, lean_object* v_b_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_){
_start:
{
uint8_t v_v_11433__boxed_2409_; size_t v_sz_boxed_2410_; size_t v_i_boxed_2411_; lean_object* v_res_2412_; 
v_v_11433__boxed_2409_ = lean_unbox(v_v_2401_);
v_sz_boxed_2410_ = lean_unbox_usize(v_sz_2403_);
lean_dec(v_sz_2403_);
v_i_boxed_2411_ = lean_unbox_usize(v_i_2404_);
lean_dec(v_i_2404_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9(v_v_11433__boxed_2409_, v_as_2402_, v_sz_boxed_2410_, v_i_boxed_2411_, v_b_2405_, v___y_2406_, v___y_2407_);
v_res_2412_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2412_, 0, _res.v0);
}
lean_dec(v___y_2407_);
lean_dec_ref(v___y_2406_);
lean_dec_ref(v_as_2402_);
return v_res_2412_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8(uint8_t v_v_2413_, lean_object* v_as_2414_, size_t v_sz_2415_, size_t v_i_2416_, lean_object* v_b_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_){
_start:
{
uint8_t v___x_2421_; 
v___x_2421_ = lean_usize_dec_lt(v_i_2416_, v_sz_2415_);
if (v___x_2421_ == 0)
{
uint8_t v_tag_2422_; 
v_tag_2422_ = 0;
struct lean_results_1 _res = {v_b_2417_, v_tag_2422_};
return _res;
}
else
{
lean_object* v___x_2423_; lean_object* v___f_2424_; lean_object* v___x_2425_; lean_object* v_a_2426_; lean_object* v___y_2427_; uint8_t v___y_2428_; 
lean_dec_ref(v_b_2417_);
v___x_2423_ = lean_box(v_v_2413_);
v___f_2424_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2424_, 0, v___x_2423_);
v___x_2425_ = lean_box(0);
v_a_2426_ = lean_array_uget_borrowed(v_as_2414_, v_i_2416_);
lean_inc(v_a_2426_);
{
struct lean_results_1 _res = l_Lean_Linter_List_binders(v_a_2426_, v___f_2424_);
v___y_2427_ = _res.v0;
v___y_2428_ = _res.v1;
}
if (v___y_2428_ == 0)
{
lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___y_2431_; uint8_t v___y_2432_; 
v___x_2429_ = lean_box(0);
lean_inc(v___y_2427_);
v___x_2430_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(v___y_2427_, v___x_2429_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v___x_2430_, v___x_2425_, v___y_2418_, v___y_2419_);
v___y_2431_ = _res.v0;
v___y_2432_ = _res.v1;
}
lean_dec(v___x_2430_);
if (v___y_2432_ == 0)
{
lean_object* v___x_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; 
lean_dec(v___y_2431_);
lean_inc(v___y_2427_);
v___x_2433_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(v___y_2427_, v___x_2429_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v___x_2433_, v___x_2425_, v___y_2418_, v___y_2419_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
lean_dec(v___x_2433_);
if (v___y_2435_ == 0)
{
lean_object* v___x_2436_; lean_object* v___y_2437_; uint8_t v___y_2438_; 
lean_dec(v___y_2434_);
v___x_2436_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(v___y_2427_, v___x_2429_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v___x_2436_, v___x_2425_, v___y_2418_, v___y_2419_);
v___y_2437_ = _res.v0;
v___y_2438_ = _res.v1;
}
lean_dec(v___x_2436_);
if (v___y_2438_ == 0)
{
lean_object* v___x_2439_; size_t v___x_2440_; size_t v___x_2441_; 
lean_dec(v___y_2437_);
v___x_2439_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__7_spec__10_spec__13___closed__0));
v___x_2440_ = ((size_t)1ULL);
v___x_2441_ = lean_usize_add(v_i_2416_, v___x_2440_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8_spec__9(v_v_2413_, v_as_2414_, v_sz_2415_, v___x_2441_, v___x_2439_, v___y_2418_, v___y_2419_);
}
else
{
uint8_t v_tag_2444_; 
v_tag_2444_ = 1;
struct lean_results_1 _res = {v___y_2437_, v_tag_2444_};
return _res;
}
}
else
{
uint8_t v_tag_2445_; 
lean_dec(v___y_2427_);
v_tag_2445_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2445_};
return _res;
}
}
else
{
uint8_t v_tag_2446_; 
lean_dec(v___y_2427_);
v_tag_2446_ = 1;
struct lean_results_1 _res = {v___y_2431_, v_tag_2446_};
return _res;
}
}
else
{
lean_object* v_ref_2447_; lean_object* v___x_2448_; lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v___x_2451_; uint8_t v_tag_2452_; 
v_ref_2447_ = lean_ctor_get(v___y_2418_, 7);
v___x_2448_ = lean_io_error_to_string(v___y_2427_);
v___x_2449_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2449_, 0, v___x_2448_);
v___x_2450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2450_, 0, v___x_2449_);
lean_inc(v_ref_2447_);
v___x_2451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2451_, 0, v_ref_2447_);
lean_ctor_set(v___x_2451_, 1, v___x_2450_);
v_tag_2452_ = 1;
struct lean_results_1 _res = {v___x_2451_, v_tag_2452_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8___boxed(lean_object* v_v_2453_, lean_object* v_as_2454_, lean_object* v_sz_2455_, lean_object* v_i_2456_, lean_object* v_b_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
uint8_t v_v_11524__boxed_2461_; size_t v_sz_boxed_2462_; size_t v_i_boxed_2463_; lean_object* v_res_2464_; 
v_v_11524__boxed_2461_ = lean_unbox(v_v_2453_);
v_sz_boxed_2462_ = lean_unbox_usize(v_sz_2455_);
lean_dec(v_sz_2455_);
v_i_boxed_2463_ = lean_unbox_usize(v_i_2456_);
lean_dec(v_i_2456_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8(v_v_11524__boxed_2461_, v_as_2454_, v_sz_boxed_2462_, v_i_boxed_2463_, v_b_2457_, v___y_2458_, v___y_2459_);
v_res_2464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2464_, 0, _res.v0);
}
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
lean_dec_ref(v_as_2454_);
return v_res_2464_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6(lean_object* v_init_2465_, uint8_t v_v_2466_, lean_object* v_n_2467_, lean_object* v_b_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
if (lean_ptr_tag(v_n_2467_) == 0)
{
lean_object* v_cs_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; size_t v_sz_2475_; size_t v___x_2476_; lean_object* v___y_2477_; uint8_t v___y_2478_; 
v_cs_2472_ = lean_ctor_get(v_n_2467_, 0);
v___x_2473_ = lean_box(0);
v___x_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2474_, 0, v___x_2473_);
lean_ctor_set(v___x_2474_, 1, v_b_2468_);
v_sz_2475_ = lean_array_size(v_cs_2472_);
v___x_2476_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7(v_init_2465_, v_v_2466_, v_cs_2472_, v_sz_2475_, v___x_2476_, v___x_2474_, v___y_2469_, v___y_2470_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
lean_object* v_fst_2479_; 
v_fst_2479_ = lean_ctor_get(v___y_2477_, 0);
if (!lean_is_scalar(v_fst_2479_))
{
lean_object* v_val_2483_; uint8_t v_tag_2484_; 
lean_inc_ref(v_fst_2479_);
lean_dec(v___y_2477_);
v_val_2483_ = lean_ctor_get(v_fst_2479_, 0);
lean_inc(v_val_2483_);
lean_dec_ref_known(v_fst_2479_, 1);
v_tag_2484_ = 0;
struct lean_results_1 _res = {v_val_2483_, v_tag_2484_};
return _res;
}
else
{
lean_object* v_snd_2480_; lean_object* v___x_2481_; uint8_t v_tag_2482_; 
v_snd_2480_ = lean_ctor_get(v___y_2477_, 1);
lean_inc(v_snd_2480_);
lean_dec(v___y_2477_);
v___x_2481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2481_, 0, v_snd_2480_);
v_tag_2482_ = 0;
struct lean_results_1 _res = {v___x_2481_, v_tag_2482_};
return _res;
}
}
else
{
uint8_t v_tag_2485_; 
v_tag_2485_ = 1;
struct lean_results_1 _res = {v___y_2477_, v_tag_2485_};
return _res;
}
}
else
{
lean_object* v_vs_2486_; lean_object* v___x_2487_; lean_object* v___x_2488_; size_t v_sz_2489_; size_t v___x_2490_; lean_object* v___y_2491_; uint8_t v___y_2492_; 
v_vs_2486_ = lean_ctor_get(v_n_2467_, 0);
v___x_2487_ = lean_box(0);
v___x_2488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2488_, 0, v___x_2487_);
lean_ctor_set(v___x_2488_, 1, v_b_2468_);
v_sz_2489_ = lean_array_size(v_vs_2486_);
v___x_2490_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__8(v_v_2466_, v_vs_2486_, v_sz_2489_, v___x_2490_, v___x_2488_, v___y_2469_, v___y_2470_);
v___y_2491_ = _res.v0;
v___y_2492_ = _res.v1;
}
if (v___y_2492_ == 0)
{
lean_object* v_fst_2493_; 
v_fst_2493_ = lean_ctor_get(v___y_2491_, 0);
if (!lean_is_scalar(v_fst_2493_))
{
lean_object* v_val_2497_; uint8_t v_tag_2498_; 
lean_inc_ref(v_fst_2493_);
lean_dec(v___y_2491_);
v_val_2497_ = lean_ctor_get(v_fst_2493_, 0);
lean_inc(v_val_2497_);
lean_dec_ref_known(v_fst_2493_, 1);
v_tag_2498_ = 0;
struct lean_results_1 _res = {v_val_2497_, v_tag_2498_};
return _res;
}
else
{
lean_object* v_snd_2494_; lean_object* v___x_2495_; uint8_t v_tag_2496_; 
v_snd_2494_ = lean_ctor_get(v___y_2491_, 1);
lean_inc(v_snd_2494_);
lean_dec(v___y_2491_);
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v_snd_2494_);
v_tag_2496_ = 0;
struct lean_results_1 _res = {v___x_2495_, v_tag_2496_};
return _res;
}
}
else
{
uint8_t v_tag_2499_; 
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2491_, v_tag_2499_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7(lean_object* v_init_2500_, uint8_t v_v_2501_, lean_object* v_as_2502_, size_t v_sz_2503_, size_t v_i_2504_, lean_object* v_b_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
uint8_t v___x_2509_; 
v___x_2509_ = lean_usize_dec_lt(v_i_2504_, v_sz_2503_);
if (v___x_2509_ == 0)
{
uint8_t v_tag_2510_; 
v_tag_2510_ = 0;
struct lean_results_1 _res = {v_b_2505_, v_tag_2510_};
return _res;
}
else
{
lean_object* v_snd_2511_; lean_object* v___x_2513_; uint8_t v_isShared_2514_; uint8_t v_isSharedCheck_2533_; 
v_snd_2511_ = lean_ctor_get(v_b_2505_, 1);
v_isSharedCheck_2533_ = !lean_is_exclusive(v_b_2505_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; 
v_unused_2534_ = lean_ctor_get(v_b_2505_, 0);
lean_dec(v_unused_2534_);
v___x_2513_ = v_b_2505_;
v_isShared_2514_ = v_isSharedCheck_2533_;
goto v_resetjp_2512_;
}
else
{
lean_inc(v_snd_2511_);
lean_dec(v_b_2505_);
v___x_2513_ = lean_box(0);
v_isShared_2514_ = v_isSharedCheck_2533_;
goto v_resetjp_2512_;
}
v_resetjp_2512_:
{
lean_object* v___x_2515_; lean_object* v_a_2516_; lean_object* v___y_2517_; uint8_t v___y_2518_; 
v___x_2515_ = lean_box(0);
v_a_2516_ = lean_array_uget_borrowed(v_as_2502_, v_i_2504_);
lean_inc(v_snd_2511_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6(v_init_2500_, v_v_2501_, v_a_2516_, v_snd_2511_, v___y_2506_, v___y_2507_);
v___y_2517_ = _res.v0;
v___y_2518_ = _res.v1;
}
if (v___y_2518_ == 0)
{
if (lean_obj_tag(v___y_2517_) == 0)
{
lean_object* v___x_2519_; lean_object* v___x_2521_; 
v___x_2519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2519_, 0, v___y_2517_);
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 0, v___x_2519_);
v___x_2521_ = v___x_2513_;
goto v_reusejp_2520_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2519_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_snd_2511_);
v___x_2521_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2520_;
}
v_reusejp_2520_:
{
uint8_t v_tag_2522_; 
v_tag_2522_ = 0;
struct lean_results_1 _res = {v___x_2521_, v_tag_2522_};
return _res;
}
}
else
{
lean_object* v_a_2524_; lean_object* v___x_2526_; 
lean_dec(v_snd_2511_);
v_a_2524_ = lean_ctor_get(v___y_2517_, 0);
lean_inc(v_a_2524_);
lean_dec_ref_known(v___y_2517_, 1);
if (v_isShared_2514_ == 0)
{
lean_ctor_set(v___x_2513_, 1, v_a_2524_);
lean_ctor_set(v___x_2513_, 0, v___x_2515_);
v___x_2526_ = v___x_2513_;
goto v_reusejp_2525_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2515_);
lean_ctor_set(v_reuseFailAlloc_2531_, 1, v_a_2524_);
v___x_2526_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2525_;
}
v_reusejp_2525_:
{
size_t v___x_2527_; size_t v___x_2528_; 
v___x_2527_ = ((size_t)1ULL);
v___x_2528_ = lean_usize_add(v_i_2504_, v___x_2527_);
v_i_2504_ = v___x_2528_;
v_b_2505_ = v___x_2526_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2532_; 
lean_del_object(v___x_2513_);
lean_dec(v_snd_2511_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2517_, v_tag_2532_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7___boxed(lean_object* v_init_2535_, lean_object* v_v_2536_, lean_object* v_as_2537_, lean_object* v_sz_2538_, lean_object* v_i_2539_, lean_object* v_b_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_){
_start:
{
uint8_t v_v_11614__boxed_2544_; size_t v_sz_boxed_2545_; size_t v_i_boxed_2546_; lean_object* v_res_2547_; 
v_v_11614__boxed_2544_ = lean_unbox(v_v_2536_);
v_sz_boxed_2545_ = lean_unbox_usize(v_sz_2538_);
lean_dec(v_sz_2538_);
v_i_boxed_2546_ = lean_unbox_usize(v_i_2539_);
lean_dec(v_i_2539_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6_spec__7(v_init_2535_, v_v_11614__boxed_2544_, v_as_2537_, v_sz_boxed_2545_, v_i_boxed_2546_, v_b_2540_, v___y_2541_, v___y_2542_);
v_res_2547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2547_, 0, _res.v0);
}
lean_dec(v___y_2542_);
lean_dec_ref(v___y_2541_);
lean_dec_ref(v_as_2537_);
return v_res_2547_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6___boxed(lean_object* v_init_2548_, lean_object* v_v_2549_, lean_object* v_n_2550_, lean_object* v_b_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_){
_start:
{
uint8_t v_v_11634__boxed_2555_; lean_object* v_res_2556_; 
v_v_11634__boxed_2555_ = lean_unbox(v_v_2549_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6(v_init_2548_, v_v_11634__boxed_2555_, v_n_2550_, v_b_2551_, v___y_2552_, v___y_2553_);
v_res_2556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2556_, 0, _res.v0);
}
lean_dec(v___y_2553_);
lean_dec_ref(v___y_2552_);
lean_dec_ref(v_n_2550_);
return v_res_2556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10(uint8_t v_v_2557_, lean_object* v_as_2558_, size_t v_sz_2559_, size_t v_i_2560_, lean_object* v_b_2561_, lean_object* v___y_2562_, lean_object* v___y_2563_){
_start:
{
uint8_t v___x_2565_; 
v___x_2565_ = lean_usize_dec_lt(v_i_2560_, v_sz_2559_);
if (v___x_2565_ == 0)
{
uint8_t v_tag_2566_; 
v_tag_2566_ = 0;
struct lean_results_1 _res = {v_b_2561_, v_tag_2566_};
return _res;
}
else
{
lean_object* v___x_2567_; lean_object* v___f_2568_; lean_object* v___x_2569_; lean_object* v_a_2570_; lean_object* v___y_2571_; uint8_t v___y_2572_; 
lean_dec_ref(v_b_2561_);
v___x_2567_ = lean_box(v_v_2557_);
v___f_2568_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2568_, 0, v___x_2567_);
v___x_2569_ = lean_box(0);
v_a_2570_ = lean_array_uget_borrowed(v_as_2558_, v_i_2560_);
lean_inc(v_a_2570_);
{
struct lean_results_1 _res = l_Lean_Linter_List_binders(v_a_2570_, v___f_2568_);
v___y_2571_ = _res.v0;
v___y_2572_ = _res.v1;
}
if (v___y_2572_ == 0)
{
lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___y_2575_; uint8_t v___y_2576_; 
v___x_2573_ = lean_box(0);
lean_inc(v___y_2571_);
v___x_2574_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(v___y_2571_, v___x_2573_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v___x_2574_, v___x_2569_, v___y_2562_, v___y_2563_);
v___y_2575_ = _res.v0;
v___y_2576_ = _res.v1;
}
lean_dec(v___x_2574_);
if (v___y_2576_ == 0)
{
lean_object* v___x_2577_; lean_object* v___y_2578_; uint8_t v___y_2579_; 
lean_dec(v___y_2575_);
lean_inc(v___y_2571_);
v___x_2577_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(v___y_2571_, v___x_2573_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v___x_2577_, v___x_2569_, v___y_2562_, v___y_2563_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
lean_dec(v___x_2577_);
if (v___y_2579_ == 0)
{
lean_object* v___x_2580_; lean_object* v___y_2581_; uint8_t v___y_2582_; 
lean_dec(v___y_2578_);
v___x_2580_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(v___y_2571_, v___x_2573_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v___x_2580_, v___x_2569_, v___y_2562_, v___y_2563_);
v___y_2581_ = _res.v0;
v___y_2582_ = _res.v1;
}
lean_dec(v___x_2580_);
if (v___y_2582_ == 0)
{
lean_object* v___x_2583_; size_t v___x_2584_; size_t v___x_2585_; 
lean_dec(v___y_2581_);
v___x_2583_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0));
v___x_2584_ = ((size_t)1ULL);
v___x_2585_ = lean_usize_add(v_i_2560_, v___x_2584_);
v_i_2560_ = v___x_2585_;
v_b_2561_ = v___x_2583_;
goto _start;
}
else
{
uint8_t v_tag_2588_; 
v_tag_2588_ = 1;
struct lean_results_1 _res = {v___y_2581_, v_tag_2588_};
return _res;
}
}
else
{
uint8_t v_tag_2589_; 
lean_dec(v___y_2571_);
v_tag_2589_ = 1;
struct lean_results_1 _res = {v___y_2578_, v_tag_2589_};
return _res;
}
}
else
{
uint8_t v_tag_2590_; 
lean_dec(v___y_2571_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2575_, v_tag_2590_};
return _res;
}
}
else
{
lean_object* v_ref_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; lean_object* v___x_2595_; uint8_t v_tag_2596_; 
v_ref_2591_ = lean_ctor_get(v___y_2562_, 7);
v___x_2592_ = lean_io_error_to_string(v___y_2571_);
v___x_2593_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
v___x_2594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2593_);
lean_inc(v_ref_2591_);
v___x_2595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2595_, 0, v_ref_2591_);
lean_ctor_set(v___x_2595_, 1, v___x_2594_);
v_tag_2596_ = 1;
struct lean_results_1 _res = {v___x_2595_, v_tag_2596_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10___boxed(lean_object* v_v_2597_, lean_object* v_as_2598_, lean_object* v_sz_2599_, lean_object* v_i_2600_, lean_object* v_b_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_){
_start:
{
uint8_t v_v_11749__boxed_2605_; size_t v_sz_boxed_2606_; size_t v_i_boxed_2607_; lean_object* v_res_2608_; 
v_v_11749__boxed_2605_ = lean_unbox(v_v_2597_);
v_sz_boxed_2606_ = lean_unbox_usize(v_sz_2599_);
lean_dec(v_sz_2599_);
v_i_boxed_2607_ = lean_unbox_usize(v_i_2600_);
lean_dec(v_i_2600_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10(v_v_11749__boxed_2605_, v_as_2598_, v_sz_boxed_2606_, v_i_boxed_2607_, v_b_2601_, v___y_2602_, v___y_2603_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec(v___y_2603_);
lean_dec_ref(v___y_2602_);
lean_dec_ref(v_as_2598_);
return v_res_2608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7(uint8_t v_v_2609_, lean_object* v_as_2610_, size_t v_sz_2611_, size_t v_i_2612_, lean_object* v_b_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_){
_start:
{
uint8_t v___x_2617_; 
v___x_2617_ = lean_usize_dec_lt(v_i_2612_, v_sz_2611_);
if (v___x_2617_ == 0)
{
uint8_t v_tag_2618_; 
v_tag_2618_ = 0;
struct lean_results_1 _res = {v_b_2613_, v_tag_2618_};
return _res;
}
else
{
lean_object* v___x_2619_; lean_object* v___f_2620_; lean_object* v___x_2621_; lean_object* v_a_2622_; lean_object* v___y_2623_; uint8_t v___y_2624_; 
lean_dec_ref(v_b_2613_);
v___x_2619_ = lean_box(v_v_2609_);
v___f_2620_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2620_, 0, v___x_2619_);
v___x_2621_ = lean_box(0);
v_a_2622_ = lean_array_uget_borrowed(v_as_2610_, v_i_2612_);
lean_inc(v_a_2622_);
{
struct lean_results_1 _res = l_Lean_Linter_List_binders(v_a_2622_, v___f_2620_);
v___y_2623_ = _res.v0;
v___y_2624_ = _res.v1;
}
if (v___y_2624_ == 0)
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___y_2627_; uint8_t v___y_2628_; 
v___x_2625_ = lean_box(0);
lean_inc(v___y_2623_);
v___x_2626_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__0(v___y_2623_, v___x_2625_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v___x_2626_, v___x_2621_, v___y_2614_, v___y_2615_);
v___y_2627_ = _res.v0;
v___y_2628_ = _res.v1;
}
lean_dec(v___x_2626_);
if (v___y_2628_ == 0)
{
lean_object* v___x_2629_; lean_object* v___y_2630_; uint8_t v___y_2631_; 
lean_dec(v___y_2627_);
lean_inc(v___y_2623_);
v___x_2629_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__2(v___y_2623_, v___x_2625_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v___x_2629_, v___x_2621_, v___y_2614_, v___y_2615_);
v___y_2630_ = _res.v0;
v___y_2631_ = _res.v1;
}
lean_dec(v___x_2629_);
if (v___y_2631_ == 0)
{
lean_object* v___x_2632_; lean_object* v___y_2633_; uint8_t v___y_2634_; 
lean_dec(v___y_2630_);
v___x_2632_ = l_List_filterTR_loop___at___00Lean_Linter_List_listVariablesLinter_spec__4(v___y_2623_, v___x_2625_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v___x_2632_, v___x_2621_, v___y_2614_, v___y_2615_);
v___y_2633_ = _res.v0;
v___y_2634_ = _res.v1;
}
lean_dec(v___x_2632_);
if (v___y_2634_ == 0)
{
lean_object* v___x_2635_; size_t v___x_2636_; size_t v___x_2637_; 
lean_dec(v___y_2633_);
v___x_2635_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_indexLinter_spec__6_spec__8_spec__12___closed__0));
v___x_2636_ = ((size_t)1ULL);
v___x_2637_ = lean_usize_add(v_i_2612_, v___x_2636_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7_spec__10(v_v_2609_, v_as_2610_, v_sz_2611_, v___x_2637_, v___x_2635_, v___y_2614_, v___y_2615_);
}
else
{
uint8_t v_tag_2640_; 
v_tag_2640_ = 1;
struct lean_results_1 _res = {v___y_2633_, v_tag_2640_};
return _res;
}
}
else
{
uint8_t v_tag_2641_; 
lean_dec(v___y_2623_);
v_tag_2641_ = 1;
struct lean_results_1 _res = {v___y_2630_, v_tag_2641_};
return _res;
}
}
else
{
uint8_t v_tag_2642_; 
lean_dec(v___y_2623_);
v_tag_2642_ = 1;
struct lean_results_1 _res = {v___y_2627_, v_tag_2642_};
return _res;
}
}
else
{
lean_object* v_ref_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; uint8_t v_tag_2648_; 
v_ref_2643_ = lean_ctor_get(v___y_2614_, 7);
v___x_2644_ = lean_io_error_to_string(v___y_2623_);
v___x_2645_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2645_, 0, v___x_2644_);
v___x_2646_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
lean_inc(v_ref_2643_);
v___x_2647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2647_, 0, v_ref_2643_);
lean_ctor_set(v___x_2647_, 1, v___x_2646_);
v_tag_2648_ = 1;
struct lean_results_1 _res = {v___x_2647_, v_tag_2648_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7___boxed(lean_object* v_v_2649_, lean_object* v_as_2650_, lean_object* v_sz_2651_, lean_object* v_i_2652_, lean_object* v_b_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_){
_start:
{
uint8_t v_v_11840__boxed_2657_; size_t v_sz_boxed_2658_; size_t v_i_boxed_2659_; lean_object* v_res_2660_; 
v_v_11840__boxed_2657_ = lean_unbox(v_v_2649_);
v_sz_boxed_2658_ = lean_unbox_usize(v_sz_2651_);
lean_dec(v_sz_2651_);
v_i_boxed_2659_ = lean_unbox_usize(v_i_2652_);
lean_dec(v_i_2652_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7(v_v_11840__boxed_2657_, v_as_2650_, v_sz_boxed_2658_, v_i_boxed_2659_, v_b_2653_, v___y_2654_, v___y_2655_);
v_res_2660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2660_, 0, _res.v0);
}
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
lean_dec_ref(v_as_2650_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6(uint8_t v_v_2661_, lean_object* v_t_2662_, lean_object* v_init_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_){
_start:
{
lean_object* v_root_2667_; lean_object* v_tail_2668_; lean_object* v___y_2669_; uint8_t v___y_2670_; 
v_root_2667_ = lean_ctor_get(v_t_2662_, 0);
v_tail_2668_ = lean_ctor_get(v_t_2662_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__6(v_init_2663_, v_v_2661_, v_root_2667_, v_init_2663_, v___y_2664_, v___y_2665_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
if (lean_obj_tag(v___y_2669_) == 0)
{
lean_object* v_a_2671_; uint8_t v_tag_2672_; 
v_a_2671_ = lean_ctor_get(v___y_2669_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___y_2669_, 1);
v_tag_2672_ = 0;
struct lean_results_1 _res = {v_a_2671_, v_tag_2672_};
return _res;
}
else
{
lean_object* v_a_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; size_t v_sz_2676_; size_t v___x_2677_; lean_object* v___y_2678_; uint8_t v___y_2679_; 
v_a_2673_ = lean_ctor_get(v___y_2669_, 0);
lean_inc(v_a_2673_);
lean_dec_ref_known(v___y_2669_, 1);
v___x_2674_ = lean_box(0);
v___x_2675_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2675_, 0, v___x_2674_);
lean_ctor_set(v___x_2675_, 1, v_a_2673_);
v_sz_2676_ = lean_array_size(v_tail_2668_);
v___x_2677_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6_spec__7(v_v_2661_, v_tail_2668_, v_sz_2676_, v___x_2677_, v___x_2675_, v___y_2664_, v___y_2665_);
v___y_2678_ = _res.v0;
v___y_2679_ = _res.v1;
}
if (v___y_2679_ == 0)
{
lean_object* v_fst_2680_; 
v_fst_2680_ = lean_ctor_get(v___y_2678_, 0);
if (!lean_is_scalar(v_fst_2680_))
{
lean_object* v_val_2683_; uint8_t v_tag_2684_; 
lean_inc_ref(v_fst_2680_);
lean_dec(v___y_2678_);
v_val_2683_ = lean_ctor_get(v_fst_2680_, 0);
lean_inc(v_val_2683_);
lean_dec_ref_known(v_fst_2680_, 1);
v_tag_2684_ = 0;
struct lean_results_1 _res = {v_val_2683_, v_tag_2684_};
return _res;
}
else
{
lean_object* v_snd_2681_; uint8_t v_tag_2682_; 
v_snd_2681_ = lean_ctor_get(v___y_2678_, 1);
lean_inc(v_snd_2681_);
lean_dec(v___y_2678_);
v_tag_2682_ = 0;
struct lean_results_1 _res = {v_snd_2681_, v_tag_2682_};
return _res;
}
}
else
{
uint8_t v_tag_2685_; 
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2678_, v_tag_2685_};
return _res;
}
}
}
else
{
uint8_t v_tag_2686_; 
v_tag_2686_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2686_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6___boxed(lean_object* v_v_2687_, lean_object* v_t_2688_, lean_object* v_init_2689_, lean_object* v___y_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_){
_start:
{
uint8_t v_v_11922__boxed_2693_; lean_object* v_res_2694_; 
v_v_11922__boxed_2693_ = lean_unbox(v_v_2687_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6(v_v_11922__boxed_2693_, v_t_2688_, v_init_2689_, v___y_2690_, v___y_2691_);
v_res_2694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2694_, 0, _res.v0);
}
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2690_);
lean_dec_ref(v_t_2688_);
return v_res_2694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_List_listVariablesLinter___lam__0(lean_object* v_stx_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_){
_start:
{
lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v_scopes_2704_; lean_object* v___x_2705_; lean_object* v_opts_2706_; lean_object* v___x_2707_; lean_object* v_name_2708_; lean_object* v_map_2709_; lean_object* v___x_2710_; 
v___x_2699_ = l_Lean_Elab_Command_instInhabitedScope_default;
v___x_2700_ = lean_st_ref_get(v___y_2697_);
v_scopes_2704_ = lean_ctor_get(v___x_2700_, 2);
lean_inc(v_scopes_2704_);
lean_dec(v___x_2700_);
v___x_2705_ = l_List_head_x21___redArg(v___x_2699_, v_scopes_2704_);
lean_dec(v_scopes_2704_);
v_opts_2706_ = lean_ctor_get(v___x_2705_, 1);
lean_inc_ref(v_opts_2706_);
lean_dec(v___x_2705_);
v___x_2707_ = l_Lean_Linter_List_linter_listVariables;
v_name_2708_ = lean_ctor_get(v___x_2707_, 0);
v_map_2709_ = lean_ctor_get(v_opts_2706_, 0);
lean_inc(v_map_2709_);
lean_dec_ref(v_opts_2706_);
v___x_2710_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2709_, v_name_2708_);
lean_dec(v_map_2709_);
if (!lean_is_scalar(v___x_2710_))
{
lean_object* v_val_2711_; 
v_val_2711_ = lean_ctor_get(v___x_2710_, 0);
lean_inc(v_val_2711_);
lean_dec_ref_known(v___x_2710_, 1);
if (lean_obj_tag(v_val_2711_) == 1)
{
uint8_t v_v_2712_; 
v_v_2712_ = lean_ctor_get_uint8(v_val_2711_, 0);
lean_dec_ref_known(v_val_2711_, 0);
if (v_v_2712_ == 0)
{
goto v___jp_2701_;
}
else
{
lean_object* v___x_2713_; lean_object* v_messages_2714_; uint8_t v___x_2715_; 
v___x_2713_ = lean_st_ref_get(v___y_2697_);
v_messages_2714_ = lean_ctor_get(v___x_2713_, 1);
lean_inc_ref(v_messages_2714_);
lean_dec(v___x_2713_);
v___x_2715_ = l_Lean_MessageLog_hasErrors(v_messages_2714_);
lean_dec_ref(v_messages_2714_);
if (v___x_2715_ == 0)
{
lean_object* v___x_2716_; lean_object* v_infoState_2717_; uint8_t v_enabled_2718_; 
v___x_2716_ = lean_st_ref_get(v___y_2697_);
v_infoState_2717_ = lean_ctor_get(v___x_2716_, 8);
lean_inc_ref(v_infoState_2717_);
lean_dec(v___x_2716_);
v_enabled_2718_ = lean_ctor_get_uint8(v_infoState_2717_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2717_);
if (v_enabled_2718_ == 0)
{
lean_object* v___x_2719_; uint8_t v_tag_2720_; 
v___x_2719_ = lean_box(0);
v_tag_2720_ = 0;
struct lean_results_1 _res = {v___x_2719_, v_tag_2720_};
return _res;
}
else
{
lean_object* v___y_2721_; uint8_t v___y_2722_; lean_object* v___x_2723_; lean_object* v___y_2724_; uint8_t v___y_2725_; 
{
struct lean_results_1 _res = l_Lean_Elab_getInfoTrees___at___00Lean_Linter_List_indexLinter_spec__0___redArg(v___y_2697_);
v___y_2721_ = _res.v0;
v___y_2722_ = _res.v1;
}
v___x_2723_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Linter_List_listVariablesLinter_spec__6(v_v_2712_, v___y_2721_, v___x_2723_, v___y_2696_, v___y_2697_);
v___y_2724_ = _res.v0;
v___y_2725_ = _res.v1;
}
lean_dec(v___y_2721_);
if (v___y_2725_ == 0)
{
uint8_t v_tag_2726_; 
lean_dec(v___y_2724_);
v_tag_2726_ = 0;
struct lean_results_1 _res = {v___x_2723_, v_tag_2726_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2724_, v___y_2725_};
return _res;
}
}
}
else
{
lean_object* v___x_2727_; uint8_t v_tag_2728_; 
v___x_2727_ = lean_box(0);
v_tag_2728_ = 0;
struct lean_results_1 _res = {v___x_2727_, v_tag_2728_};
return _res;
}
}
}
else
{
lean_dec(v_val_2711_);
goto v___jp_2701_;
}
}
else
{
goto v___jp_2701_;
}
v___jp_2701_:
{
lean_object* v___x_2702_; uint8_t v_tag_2703_; 
v___x_2702_ = lean_box(0);
v_tag_2703_ = 0;
struct lean_results_1 _res = {v___x_2702_, v_tag_2703_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_List_listVariablesLinter___lam__0___boxed(lean_object* v_stx_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_){
_start:
{
lean_object* v_res_2733_; 
{
struct lean_results_1 _res = l_Lean_Linter_List_listVariablesLinter___lam__0(v_stx_2729_, v___y_2730_, v___y_2731_);
v_res_2733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2733_, 0, _res.v0);
}
lean_dec(v___y_2731_);
lean_dec_ref(v___y_2730_);
lean_dec(v_stx_2729_);
return v_res_2733_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1(lean_object* v_as_2747_, lean_object* v_as_x27_2748_, lean_object* v_b_2749_, lean_object* v_a_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___redArg(v_as_x27_2748_, v_b_2749_, v___y_2751_, v___y_2752_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1___boxed(lean_object* v_as_2756_, lean_object* v_as_x27_2757_, lean_object* v_b_2758_, lean_object* v_a_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_){
_start:
{
lean_object* v_res_2763_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__1(v_as_2756_, v_as_x27_2757_, v_b_2758_, v_a_2759_, v___y_2760_, v___y_2761_);
v_res_2763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2763_, 0, _res.v0);
}
lean_dec(v___y_2761_);
lean_dec_ref(v___y_2760_);
lean_dec(v_as_x27_2757_);
lean_dec(v_as_2756_);
return v_res_2763_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3(lean_object* v_as_2764_, lean_object* v_as_x27_2765_, lean_object* v_b_2766_, lean_object* v_a_2767_, lean_object* v___y_2768_, lean_object* v___y_2769_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___redArg(v_as_x27_2765_, v_b_2766_, v___y_2768_, v___y_2769_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3___boxed(lean_object* v_as_2773_, lean_object* v_as_x27_2774_, lean_object* v_b_2775_, lean_object* v_a_2776_, lean_object* v___y_2777_, lean_object* v___y_2778_, lean_object* v___y_2779_){
_start:
{
lean_object* v_res_2780_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__3(v_as_2773_, v_as_x27_2774_, v_b_2775_, v_a_2776_, v___y_2777_, v___y_2778_);
v_res_2780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2780_, 0, _res.v0);
}
lean_dec(v___y_2778_);
lean_dec_ref(v___y_2777_);
lean_dec(v_as_x27_2774_);
lean_dec(v_as_2773_);
return v_res_2780_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5(lean_object* v_as_2781_, lean_object* v_as_x27_2782_, lean_object* v_b_2783_, lean_object* v_a_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___redArg(v_as_x27_2782_, v_b_2783_, v___y_2785_, v___y_2786_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5___boxed(lean_object* v_as_2790_, lean_object* v_as_x27_2791_, lean_object* v_b_2792_, lean_object* v_a_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_){
_start:
{
lean_object* v_res_2797_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Linter_List_listVariablesLinter_spec__5(v_as_2790_, v_as_x27_2791_, v_b_2792_, v_a_2793_, v___y_2794_, v___y_2795_);
v_res_2797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2797_, 0, _res.v0);
}
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec(v_as_x27_2791_);
lean_dec(v_as_2790_);
return v_res_2797_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2799_; 
v___x_2799_ = ((lean_object*)(l_Lean_Linter_List_listVariablesLinter));
return l_Lean_Elab_Command_addLinter(v___x_2799_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2____boxed(lean_object* v_a_2802_){
_start:
{
lean_object* v_res_2803_; 
{
struct lean_results_1 _res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2_();
v_res_2803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2803_, 0, _res.v0);
}
return v_res_2803_;
}
}
lean_object* runtime_initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Linter_List(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_95049808____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_List_linter_indexVariables = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_List_linter_indexVariables);
lean_dec_ref(res);
res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_3536400388____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Linter_List_linter_listVariables = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Linter_List_linter_listVariables);
lean_dec_ref(res);
res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_88313950____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Linter_List_0__Lean_Linter_List_initFn_00___x40_Lean_Linter_List_4228040398____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Linter_List(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Linter_Basic(uint8_t builtin);
lean_object* initialize_Lean_Elab_InfoTree_Util(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Linter_List(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Linter_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_InfoTree_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Linter_List(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Linter_List(builtin);
}
#ifdef __cplusplus
}
#endif
