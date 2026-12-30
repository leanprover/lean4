// Lean compiler output
// Module: Lean.Widget.UserWidget
// Imports: public import Lean.Elab.Eval public import Lean.Server.Rpc.RequestHandling import Lean.Language.Lean.Util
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
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ofExcept___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_getObjValD(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Name_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_UInt64_fromJson_x3f(lean_object*);
struct lean_results_1 l_Lean_Json_getStr_x3f(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonRange_fromJson(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_uint64_to_nat(uint64_t);
lean_object* l_Lean_bignumToJson(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_mkObj(lean_object*);
lean_object* l_Lean_Lsp_instToJsonRange_toJson(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Lsp_instFromJsonPosition_fromJson(lean_object*);
lean_object* l_Lean_Elab_Info_pos_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_tailPos_x3f(lean_object*);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_add___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Std_DTreeMap_Internal_Impl_erase___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_evalExpr_x27___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Lean_FileMap_lspPosToUtf8Pos(lean_object*, lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_endPos(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
lean_object* l_Lean_Server_Snapshots_Snapshot_env(lean_object*);
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Server_RequestM_runTermElabM___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Server_RequestM_withWaitFindSnap___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_initializing();
lean_object* lean_mk_io_user_error(lean_object*);
extern lean_object* l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures;
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Prod_map___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
struct lean_results_1 l_Lean_Server_RequestM_mapTaskCheap___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Elab_InfoTree_deepestNodes___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Server_RequestError_ofIoError(lean_object*);
lean_object* l_Lean_Language_Lean_findInfoTreeAtPos(lean_object*, lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_Server_RequestM_mapTaskCostly___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_declareBuiltin(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Attribute_Builtin_ensureNoArgs(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
lean_object* l_Lean_Lsp_instToJsonPosition_toJson(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_id___boxed(lean_object*, lean_object*);
uint64_t lean_string_hash(lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Widget"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__2 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__2_value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__2_value),LEAN_SCALAR_PTR_LITERAL(222, 167, 125, 136, 228, 207, 28, 37)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "WidgetInstance"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__0 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__0_value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 26, 248, 187, 7, 143, 98, 88)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instToModuleModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_id___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Widget_instToModuleModule___closed__0 = (const lean_object*)&l_Lean_Widget_instToModuleModule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToModuleModule = (const lean_object*)&l_Lean_Widget_instToModuleModule___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addBuiltinModule(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addBuiltinModule___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0(lean_object*, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(238, 115, 46, 200, 151, 151, 185, 65)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "UserWidget"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__6_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(121, 103, 214, 126, 13, 168, 26, 227)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__7_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(92, 251, 38, 1, 61, 247, 222, 51)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__9_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(125, 50, 155, 99, 229, 150, 16, 192)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__10_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 81, 65, 205, 201, 62, 183, 195)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "moduleRegistry"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__12_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(52, 46, 162, 28, 144, 98, 40, 33)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*7 + 8, .m_other = 7, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__13_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__8_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6(lean_object*);
static const lean_array_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Invalid attribute scope: Attribute `["};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "]` must be global, not `"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "global"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__6_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__7 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__7_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__8 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "addBuiltinModule"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "A widget module with the same hash (JS source code) was already registered at "};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__8_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ToModule"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__8_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__8_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__9_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toModule"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__9_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__9_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__10_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 84, .m_capacity = 84, .m_length = 83, .m_data = "A builtin widget module with the same hash (JS source code) was already registered."};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__10_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__10_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static const lean_array_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "widgetModuleAttrImpl"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 203, 59, 214, 15, 221, 203, 217)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "Registers a widget module. Its type must implement Lean.Widget.ToModule."};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "(builtin) "};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "builtin_widget_module"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(247, 42, 123, 194, 197, 140, 191, 110)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "widget_module"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(127, 72, 138, 198, 227, 75, 129, 42)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_widgetModuleAttrImpl;
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hash"};
static const lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0_value;
static const lean_string_object l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "pos"};
static const lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1 = (const lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1_value;
static const lean_array_object l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2 = (const lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonGetWidgetSourceParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams = (const lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "GetWidgetSourceParams"};
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(235, 36, 203, 156, 237, 33, 76, 231)}};
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3;
static const lean_ctor_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(191, 103, 194, 67, 121, 216, 187, 106)}};
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__4 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6;
static const lean_string_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8;
static const lean_ctor_object l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(175, 67, 188, 228, 198, 126, 180, 88)}};
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__9 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__9_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11;
static lean_once_cell_t l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonGetWidgetSourceParams___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams = (const lean_object*)&l_Lean_Widget_instFromJsonGetWidgetSourceParams___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instInhabitedWidgetSource_default = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instInhabitedWidgetSource = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value;
static const lean_string_object l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "sourcetext"};
static const lean_object* l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonWidgetSource_toJson(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonWidgetSource___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonWidgetSource_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonWidgetSource___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonWidgetSource___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonWidgetSource = (const lean_object*)&l_Lean_Widget_instToJsonWidgetSource___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "WidgetSource"};
static const lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(175, 228, 124, 26, 26, 173, 31, 40)}};
static const lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1 = (const lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2;
static lean_once_cell_t l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3;
static const lean_ctor_object l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(46, 49, 211, 208, 134, 118, 118, 141)}};
static const lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__4 = (const lean_object*)&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5;
static lean_once_cell_t l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6;
static lean_once_cell_t l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonWidgetSource_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonWidgetSource___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonWidgetSource_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonWidgetSource___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonWidgetSource___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonWidgetSource = (const lean_object*)&l_Lean_Widget_instFromJsonWidgetSource___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Widget_getWidgetSource___lam__0(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__3(uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_getWidgetSource___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "No widget module with hash "};
static const lean_object* l_Lean_Widget_getWidgetSource___closed__0 = (const lean_object*)&l_Lean_Widget_getWidgetSource___closed__0_value;
static const lean_string_object l_Lean_Widget_getWidgetSource___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " registered"};
static const lean_object* l_Lean_Widget_getWidgetSource___closed__1 = (const lean_object*)&l_Lean_Widget_getWidgetSource___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Cannot decode params in RPC call '"};
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__0 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__0_value;
static const lean_string_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__1 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__1_value;
static const lean_string_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = ")'\n"};
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__2 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__2_value;
static const lean_string_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Outdated RPC session"};
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__3 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__3_value;
static const lean_ctor_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__3_value),LEAN_SCALAR_PTR_LITERAL(9, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__4 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1(lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Failed to register builtin RPC call handler for '"};
static const lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__0 = (const lean_object*)&l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__0_value;
static const lean_string_object l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1 = (const lean_object*)&l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1_value;
static const lean_string_object l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = ": only possible during initialization"};
static const lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__2 = (const lean_object*)&l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__2_value;
static const lean_string_object l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = ": already registered"};
static const lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__3 = (const lean_object*)&l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "getWidgetSource"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(119, 105, 173, 159, 3, 254, 1, 84)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_getWidgetSource___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_global_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_global_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_local_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_local_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object*);
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "panelWidgetsExt"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__11_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__3_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(45, 5, 183, 119, 198, 138, 143, 105)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 8, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Widget_evalPanelWidgets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_evalPanelWidgets___closed__0 = (const lean_object*)&l_Lean_Widget_evalPanelWidgets___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_evalPanelWidgets(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_evalPanelWidgets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___redArg(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___redArg(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped(lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0(uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__2(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_addPanelWidgetLocal___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___closed__0 = (const lean_object*)&l_Lean_Widget_addPanelWidgetLocal___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___lam__1(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget(lean_object*, lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_WidgetInstance_ofHash(uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_WidgetInstance_ofHash___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0;
static lean_once_cell_t l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_savePanelWidgetInfo(uint64_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_savePanelWidgetInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Widget_instInhabitedUserWidgetDefinition_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value),((lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0_value)}};
static const lean_object* l_Lean_Widget_instInhabitedUserWidgetDefinition_default___closed__0 = (const lean_object*)&l_Lean_Widget_instInhabitedUserWidgetDefinition_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instInhabitedUserWidgetDefinition_default = (const lean_object*)&l_Lean_Widget_instInhabitedUserWidgetDefinition_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instInhabitedUserWidgetDefinition = (const lean_object*)&l_Lean_Widget_instInhabitedUserWidgetDefinition_default___closed__0_value;
static const lean_string_object l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "name"};
static const lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0_value;
static const lean_string_object l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "javascript"};
static const lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1 = (const lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition_toJson(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonUserWidgetDefinition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonUserWidgetDefinition_toJson, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition___closed__0 = (const lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition = (const lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition___closed__0_value;
static const lean_string_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "UserWidgetDefinition"};
static const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value_aux_1),((lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(217, 148, 125, 199, 96, 60, 76, 213)}};
static const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1 = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3;
static const lean_ctor_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 246, 234, 130, 97, 205, 144, 82)}};
static const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__4 = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__4_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7;
static const lean_ctor_object l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1_value),LEAN_SCALAR_PTR_LITERAL(124, 118, 184, 62, 15, 192, 226, 192)}};
static const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__8 = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__8_value;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10;
static lean_once_cell_t l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonUserWidgetDefinition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition___closed__0 = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition = (const lean_object*)&l_Lean_Widget_instFromJsonUserWidgetDefinition___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instToModuleUserWidgetDefinition___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition___closed__0 = (const lean_object*)&l_Lean_Widget_instToModuleUserWidgetDefinition___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition = (const lean_object*)&l_Lean_Widget_instToModuleUserWidgetDefinition___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_stringToMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___closed__0 = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "javascriptHash"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "props"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "range"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_21__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_21_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_21__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_21_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_21__value;
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_44__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_44_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_44__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_44_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_44__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_enc_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodablePanelWidgetInstance_enc_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__0 = (const lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__0_value;
static const lean_closure_object l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__1 = (const lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__0_value),((lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__1_value)}};
static const lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__2 = (const lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance = (const lean_object*)&l_Lean_Widget_instRpcEncodablePanelWidgetInstance___closed__2_value;
static const lean_string_object l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "widgets"};
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10__value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10____boxed(lean_object*);
static const lean_closure_object l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_15__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_15__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_15_ = (const lean_object*)&l_Lean_Widget_instFromJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_15__value;
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_32_(lean_object*);
static const lean_closure_object l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_38__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_32_, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_38_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_38__value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_38_ = (const lean_object*)&l_Lean_Widget_instToJsonRpcEncodablePacket___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_38__value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "expected JSON array, got '"};
static const lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___closed__0 = (const lean_object*)&l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1____boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__0 = (const lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__0_value;
static const lean_closure_object l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__1 = (const lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__1_value;
static const lean_ctor_object l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__0_value),((lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__1_value)}};
static const lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__2 = (const lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse = (const lean_object*)&l_Lean_Widget_instRpcEncodableGetWidgetsResponse___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Widget_getWidgets___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_getWidgets___lam__1___closed__0 = (const lean_object*)&l_Lean_Widget_getWidgets___lam__1___closed__0_value;
static const lean_array_object l_Lean_Widget_getWidgets___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Widget_getWidgets___lam__1___closed__1 = (const lean_object*)&l_Lean_Widget_getWidgets___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "getWidgets"};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(242, 47, 106, 136, 147, 253, 78, 115)}};
static const lean_ctor_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(92, 94, 165, 187, 253, 193, 202, 121)}};
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Widget_getWidgets___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(lean_object* v_e_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; uint8_t v___x_15_; uint8_t v___x_16_; 
v___x_14_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__3));
v___x_15_ = 1;
v___x_16_ = 1;
return l_Lean_Meta_evalExpr_x27___redArg(v___x_14_, v_e_8_, v___x_15_, v___x_16_, v_a_9_, v_a_10_, v_a_11_, v_a_12_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___boxed(lean_object* v_e_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(v_e_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v_a_23_);
lean_dec_ref(v_a_22_);
lean_dec(v_a_21_);
lean_dec_ref(v_a_20_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(lean_object* v_e_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___x_37_; uint8_t v___x_38_; uint8_t v___x_39_; 
v___x_37_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___closed__1));
v___x_38_ = 1;
v___x_39_ = 1;
return l_Lean_Meta_evalExpr_x27___redArg(v___x_37_, v_e_31_, v___x_38_, v___x_39_, v_a_32_, v_a_33_, v_a_34_, v_a_35_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe___boxed(lean_object* v_e_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(v_e_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v_a_46_);
lean_dec_ref(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; uint8_t v_tag_54_; 
v___x_52_ = lean_box(1);
v___x_53_ = lean_st_mk_ref(v___x_52_);
v_tag_54_ = 0;
struct lean_results_1 _res = {v___x_53_, v_tag_54_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2____boxed(lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2_();
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(uint64_t v_k_57_, lean_object* v_v_58_, lean_object* v_t_59_){
_start:
{
if (!lean_is_scalar(v_t_59_))
{
lean_object* v_size_60_; lean_object* v_k_61_; lean_object* v_v_62_; lean_object* v_l_63_; lean_object* v_r_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_330_; 
v_size_60_ = lean_ctor_get(v_t_59_, 0);
v_k_61_ = lean_ctor_get(v_t_59_, 1);
v_v_62_ = lean_ctor_get(v_t_59_, 2);
v_l_63_ = lean_ctor_get(v_t_59_, 3);
v_r_64_ = lean_ctor_get(v_t_59_, 4);
v_isSharedCheck_330_ = !lean_is_exclusive(v_t_59_);
if (v_isSharedCheck_330_ == 0)
{
v___x_66_ = v_t_59_;
v_isShared_67_ = v_isSharedCheck_330_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_r_64_);
lean_inc(v_l_63_);
lean_inc(v_v_62_);
lean_inc(v_k_61_);
lean_inc(v_size_60_);
lean_dec(v_t_59_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_330_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
uint64_t v___x_68_; uint8_t v___x_69_; 
v___x_68_ = lean_unbox_uint64(v_k_61_);
v___x_69_ = lean_uint64_dec_lt(v_k_57_, v___x_68_);
if (v___x_69_ == 0)
{
uint64_t v___x_70_; uint8_t v___x_71_; 
v___x_70_ = lean_unbox_uint64(v_k_61_);
v___x_71_ = lean_uint64_dec_eq(v_k_57_, v___x_70_);
if (v___x_71_ == 0)
{
lean_object* v_impl_72_; lean_object* v___x_73_; 
lean_dec(v_size_60_);
v_impl_72_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v_k_57_, v_v_58_, v_r_64_);
v___x_73_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_63_))
{
lean_object* v_size_74_; lean_object* v_size_75_; lean_object* v_k_76_; lean_object* v_v_77_; lean_object* v_l_78_; lean_object* v_r_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v___x_82_; 
v_size_74_ = lean_ctor_get(v_l_63_, 0);
v_size_75_ = lean_ctor_get(v_impl_72_, 0);
v_k_76_ = lean_ctor_get(v_impl_72_, 1);
v_v_77_ = lean_ctor_get(v_impl_72_, 2);
v_l_78_ = lean_ctor_get(v_impl_72_, 3);
lean_inc(v_l_78_);
v_r_79_ = lean_ctor_get(v_impl_72_, 4);
v___x_80_ = lean_unsigned_to_nat(3u);
v___x_81_ = lean_nat_mul(v___x_80_, v_size_74_);
v___x_82_ = lean_nat_dec_lt(v___x_81_, v_size_75_);
lean_dec(v___x_81_);
if (v___x_82_ == 0)
{
lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_86_; 
lean_dec(v_l_78_);
v___x_83_ = lean_nat_add(v___x_73_, v_size_74_);
v___x_84_ = lean_nat_add(v___x_83_, v_size_75_);
lean_dec(v___x_83_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_impl_72_);
lean_ctor_set(v___x_66_, 0, v___x_84_);
v___x_86_ = v___x_66_;
goto v_reusejp_85_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_84_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_87_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_87_, 3, v_l_63_);
lean_ctor_set(v_reuseFailAlloc_87_, 4, v_impl_72_);
v___x_86_ = v_reuseFailAlloc_87_;
goto v_reusejp_85_;
}
v_reusejp_85_:
{
return v___x_86_;
}
}
else
{
lean_object* v___x_89_; uint8_t v_isShared_90_; uint8_t v_isSharedCheck_142_; 
lean_inc(v_r_79_);
lean_inc(v_v_77_);
lean_inc(v_k_76_);
lean_inc(v_size_75_);
v_isSharedCheck_142_ = !lean_is_exclusive(v_impl_72_);
if (v_isSharedCheck_142_ == 0)
{
lean_object* v_unused_143_; lean_object* v_unused_144_; lean_object* v_unused_145_; lean_object* v_unused_146_; lean_object* v_unused_147_; 
v_unused_143_ = lean_ctor_get(v_impl_72_, 4);
lean_dec(v_unused_143_);
v_unused_144_ = lean_ctor_get(v_impl_72_, 3);
lean_dec(v_unused_144_);
v_unused_145_ = lean_ctor_get(v_impl_72_, 2);
lean_dec(v_unused_145_);
v_unused_146_ = lean_ctor_get(v_impl_72_, 1);
lean_dec(v_unused_146_);
v_unused_147_ = lean_ctor_get(v_impl_72_, 0);
lean_dec(v_unused_147_);
v___x_89_ = v_impl_72_;
v_isShared_90_ = v_isSharedCheck_142_;
goto v_resetjp_88_;
}
else
{
lean_dec(v_impl_72_);
v___x_89_ = lean_box(0);
v_isShared_90_ = v_isSharedCheck_142_;
goto v_resetjp_88_;
}
v_resetjp_88_:
{
lean_object* v_size_91_; lean_object* v_k_92_; lean_object* v_v_93_; lean_object* v_l_94_; lean_object* v_r_95_; lean_object* v_size_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v_size_91_ = lean_ctor_get(v_l_78_, 0);
v_k_92_ = lean_ctor_get(v_l_78_, 1);
v_v_93_ = lean_ctor_get(v_l_78_, 2);
v_l_94_ = lean_ctor_get(v_l_78_, 3);
v_r_95_ = lean_ctor_get(v_l_78_, 4);
v_size_96_ = lean_ctor_get(v_r_79_, 0);
v___x_97_ = lean_unsigned_to_nat(2u);
v___x_98_ = lean_nat_mul(v___x_97_, v_size_96_);
v___x_99_ = lean_nat_dec_lt(v_size_91_, v___x_98_);
lean_dec(v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_127_; 
lean_inc(v_r_95_);
lean_inc(v_l_94_);
lean_inc(v_v_93_);
lean_inc(v_k_92_);
v_isSharedCheck_127_ = !lean_is_exclusive(v_l_78_);
if (v_isSharedCheck_127_ == 0)
{
lean_object* v_unused_128_; lean_object* v_unused_129_; lean_object* v_unused_130_; lean_object* v_unused_131_; lean_object* v_unused_132_; 
v_unused_128_ = lean_ctor_get(v_l_78_, 4);
lean_dec(v_unused_128_);
v_unused_129_ = lean_ctor_get(v_l_78_, 3);
lean_dec(v_unused_129_);
v_unused_130_ = lean_ctor_get(v_l_78_, 2);
lean_dec(v_unused_130_);
v_unused_131_ = lean_ctor_get(v_l_78_, 1);
lean_dec(v_unused_131_);
v_unused_132_ = lean_ctor_get(v_l_78_, 0);
lean_dec(v_unused_132_);
v___x_101_ = v_l_78_;
v_isShared_102_ = v_isSharedCheck_127_;
goto v_resetjp_100_;
}
else
{
lean_dec(v_l_78_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_127_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___y_106_; lean_object* v___y_107_; lean_object* v___y_108_; lean_object* v___y_117_; 
v___x_103_ = lean_nat_add(v___x_73_, v_size_74_);
v___x_104_ = lean_nat_add(v___x_103_, v_size_75_);
lean_dec(v_size_75_);
if (!lean_is_scalar(v_l_94_))
{
lean_object* v_size_125_; 
v_size_125_ = lean_ctor_get(v_l_94_, 0);
lean_inc(v_size_125_);
v___y_117_ = v_size_125_;
goto v___jp_116_;
}
else
{
lean_object* v___x_126_; 
v___x_126_ = lean_unsigned_to_nat(0u);
v___y_117_ = v___x_126_;
goto v___jp_116_;
}
v___jp_105_:
{
lean_object* v___x_109_; lean_object* v___x_111_; 
v___x_109_ = lean_nat_add(v___y_106_, v___y_108_);
lean_dec(v___y_108_);
lean_dec(v___y_106_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 4, v_r_79_);
lean_ctor_set(v___x_101_, 3, v_r_95_);
lean_ctor_set(v___x_101_, 2, v_v_77_);
lean_ctor_set(v___x_101_, 1, v_k_76_);
lean_ctor_set(v___x_101_, 0, v___x_109_);
v___x_111_ = v___x_101_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_115_, 1, v_k_76_);
lean_ctor_set(v_reuseFailAlloc_115_, 2, v_v_77_);
lean_ctor_set(v_reuseFailAlloc_115_, 3, v_r_95_);
lean_ctor_set(v_reuseFailAlloc_115_, 4, v_r_79_);
v___x_111_ = v_reuseFailAlloc_115_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
lean_object* v___x_113_; 
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v___x_111_);
lean_ctor_set(v___x_89_, 3, v___y_107_);
lean_ctor_set(v___x_89_, 2, v_v_93_);
lean_ctor_set(v___x_89_, 1, v_k_92_);
lean_ctor_set(v___x_89_, 0, v___x_104_);
v___x_113_ = v___x_89_;
goto v_reusejp_112_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_114_, 1, v_k_92_);
lean_ctor_set(v_reuseFailAlloc_114_, 2, v_v_93_);
lean_ctor_set(v_reuseFailAlloc_114_, 3, v___y_107_);
lean_ctor_set(v_reuseFailAlloc_114_, 4, v___x_111_);
v___x_113_ = v_reuseFailAlloc_114_;
goto v_reusejp_112_;
}
v_reusejp_112_:
{
return v___x_113_;
}
}
}
v___jp_116_:
{
lean_object* v___x_118_; lean_object* v___x_120_; 
v___x_118_ = lean_nat_add(v___x_103_, v___y_117_);
lean_dec(v___y_117_);
lean_dec(v___x_103_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_l_94_);
lean_ctor_set(v___x_66_, 0, v___x_118_);
v___x_120_ = v___x_66_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_118_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_124_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_124_, 3, v_l_63_);
lean_ctor_set(v_reuseFailAlloc_124_, 4, v_l_94_);
v___x_120_ = v_reuseFailAlloc_124_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_121_; 
v___x_121_ = lean_nat_add(v___x_73_, v_size_96_);
if (!lean_is_scalar(v_r_95_))
{
lean_object* v_size_122_; 
v_size_122_ = lean_ctor_get(v_r_95_, 0);
lean_inc(v_size_122_);
v___y_106_ = v___x_121_;
v___y_107_ = v___x_120_;
v___y_108_ = v_size_122_;
goto v___jp_105_;
}
else
{
lean_object* v___x_123_; 
v___x_123_ = lean_unsigned_to_nat(0u);
v___y_106_ = v___x_121_;
v___y_107_ = v___x_120_;
v___y_108_ = v___x_123_;
goto v___jp_105_;
}
}
}
}
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_137_; 
v___x_133_ = lean_nat_add(v___x_73_, v_size_74_);
v___x_134_ = lean_nat_add(v___x_133_, v_size_75_);
lean_dec(v_size_75_);
v___x_135_ = lean_nat_add(v___x_133_, v_size_91_);
lean_dec(v___x_133_);
if (v_isShared_90_ == 0)
{
lean_ctor_set(v___x_89_, 4, v_l_78_);
lean_ctor_set(v___x_89_, 3, v_l_63_);
lean_ctor_set(v___x_89_, 2, v_v_62_);
lean_ctor_set(v___x_89_, 1, v_k_61_);
lean_ctor_set(v___x_89_, 0, v___x_135_);
v___x_137_ = v___x_89_;
goto v_reusejp_136_;
}
else
{
lean_object* v_reuseFailAlloc_141_; 
v_reuseFailAlloc_141_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_141_, 0, v___x_135_);
lean_ctor_set(v_reuseFailAlloc_141_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_141_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_141_, 3, v_l_63_);
lean_ctor_set(v_reuseFailAlloc_141_, 4, v_l_78_);
v___x_137_ = v_reuseFailAlloc_141_;
goto v_reusejp_136_;
}
v_reusejp_136_:
{
lean_object* v___x_139_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_r_79_);
lean_ctor_set(v___x_66_, 3, v___x_137_);
lean_ctor_set(v___x_66_, 2, v_v_77_);
lean_ctor_set(v___x_66_, 1, v_k_76_);
lean_ctor_set(v___x_66_, 0, v___x_134_);
v___x_139_ = v___x_66_;
goto v_reusejp_138_;
}
else
{
lean_object* v_reuseFailAlloc_140_; 
v_reuseFailAlloc_140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_140_, 0, v___x_134_);
lean_ctor_set(v_reuseFailAlloc_140_, 1, v_k_76_);
lean_ctor_set(v_reuseFailAlloc_140_, 2, v_v_77_);
lean_ctor_set(v_reuseFailAlloc_140_, 3, v___x_137_);
lean_ctor_set(v_reuseFailAlloc_140_, 4, v_r_79_);
v___x_139_ = v_reuseFailAlloc_140_;
goto v_reusejp_138_;
}
v_reusejp_138_:
{
return v___x_139_;
}
}
}
}
}
}
else
{
lean_object* v_l_148_; 
v_l_148_ = lean_ctor_get(v_impl_72_, 3);
lean_inc(v_l_148_);
if (!lean_is_scalar(v_l_148_))
{
lean_object* v_r_149_; lean_object* v_k_150_; lean_object* v_v_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_174_; 
v_r_149_ = lean_ctor_get(v_impl_72_, 4);
v_k_150_ = lean_ctor_get(v_impl_72_, 1);
v_v_151_ = lean_ctor_get(v_impl_72_, 2);
v_isSharedCheck_174_ = !lean_is_exclusive(v_impl_72_);
if (v_isSharedCheck_174_ == 0)
{
lean_object* v_unused_175_; lean_object* v_unused_176_; 
v_unused_175_ = lean_ctor_get(v_impl_72_, 3);
lean_dec(v_unused_175_);
v_unused_176_ = lean_ctor_get(v_impl_72_, 0);
lean_dec(v_unused_176_);
v___x_153_ = v_impl_72_;
v_isShared_154_ = v_isSharedCheck_174_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_r_149_);
lean_inc(v_v_151_);
lean_inc(v_k_150_);
lean_dec(v_impl_72_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_174_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v_k_155_; lean_object* v_v_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_170_; 
v_k_155_ = lean_ctor_get(v_l_148_, 1);
v_v_156_ = lean_ctor_get(v_l_148_, 2);
v_isSharedCheck_170_ = !lean_is_exclusive(v_l_148_);
if (v_isSharedCheck_170_ == 0)
{
lean_object* v_unused_171_; lean_object* v_unused_172_; lean_object* v_unused_173_; 
v_unused_171_ = lean_ctor_get(v_l_148_, 4);
lean_dec(v_unused_171_);
v_unused_172_ = lean_ctor_get(v_l_148_, 3);
lean_dec(v_unused_172_);
v_unused_173_ = lean_ctor_get(v_l_148_, 0);
lean_dec(v_unused_173_);
v___x_158_ = v_l_148_;
v_isShared_159_ = v_isSharedCheck_170_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_v_156_);
lean_inc(v_k_155_);
lean_dec(v_l_148_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_170_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_160_; lean_object* v___x_162_; 
v___x_160_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_149_, 2);
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 4, v_r_149_);
lean_ctor_set(v___x_158_, 3, v_r_149_);
lean_ctor_set(v___x_158_, 2, v_v_62_);
lean_ctor_set(v___x_158_, 1, v_k_61_);
lean_ctor_set(v___x_158_, 0, v___x_73_);
v___x_162_ = v___x_158_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v___x_73_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v_r_149_);
lean_ctor_set(v_reuseFailAlloc_169_, 4, v_r_149_);
v___x_162_ = v_reuseFailAlloc_169_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
lean_object* v___x_164_; 
lean_inc(v_r_149_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 3, v_r_149_);
lean_ctor_set(v___x_153_, 0, v___x_73_);
v___x_164_ = v___x_153_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v___x_73_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_k_150_);
lean_ctor_set(v_reuseFailAlloc_168_, 2, v_v_151_);
lean_ctor_set(v_reuseFailAlloc_168_, 3, v_r_149_);
lean_ctor_set(v_reuseFailAlloc_168_, 4, v_r_149_);
v___x_164_ = v_reuseFailAlloc_168_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_166_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v___x_164_);
lean_ctor_set(v___x_66_, 3, v___x_162_);
lean_ctor_set(v___x_66_, 2, v_v_156_);
lean_ctor_set(v___x_66_, 1, v_k_155_);
lean_ctor_set(v___x_66_, 0, v___x_160_);
v___x_166_ = v___x_66_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_160_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v_k_155_);
lean_ctor_set(v_reuseFailAlloc_167_, 2, v_v_156_);
lean_ctor_set(v_reuseFailAlloc_167_, 3, v___x_162_);
lean_ctor_set(v_reuseFailAlloc_167_, 4, v___x_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
}
}
}
else
{
lean_object* v_r_177_; 
v_r_177_ = lean_ctor_get(v_impl_72_, 4);
lean_inc(v_r_177_);
if (!lean_is_scalar(v_r_177_))
{
lean_object* v_k_178_; lean_object* v_v_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_190_; 
v_k_178_ = lean_ctor_get(v_impl_72_, 1);
v_v_179_ = lean_ctor_get(v_impl_72_, 2);
v_isSharedCheck_190_ = !lean_is_exclusive(v_impl_72_);
if (v_isSharedCheck_190_ == 0)
{
lean_object* v_unused_191_; lean_object* v_unused_192_; lean_object* v_unused_193_; 
v_unused_191_ = lean_ctor_get(v_impl_72_, 4);
lean_dec(v_unused_191_);
v_unused_192_ = lean_ctor_get(v_impl_72_, 3);
lean_dec(v_unused_192_);
v_unused_193_ = lean_ctor_get(v_impl_72_, 0);
lean_dec(v_unused_193_);
v___x_181_ = v_impl_72_;
v_isShared_182_ = v_isSharedCheck_190_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_v_179_);
lean_inc(v_k_178_);
lean_dec(v_impl_72_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_190_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = lean_unsigned_to_nat(3u);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 4, v_l_148_);
lean_ctor_set(v___x_181_, 2, v_v_62_);
lean_ctor_set(v___x_181_, 1, v_k_61_);
lean_ctor_set(v___x_181_, 0, v___x_73_);
v___x_185_ = v___x_181_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_189_; 
v_reuseFailAlloc_189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_189_, 0, v___x_73_);
lean_ctor_set(v_reuseFailAlloc_189_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_189_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_189_, 3, v_l_148_);
lean_ctor_set(v_reuseFailAlloc_189_, 4, v_l_148_);
v___x_185_ = v_reuseFailAlloc_189_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_187_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_r_177_);
lean_ctor_set(v___x_66_, 3, v___x_185_);
lean_ctor_set(v___x_66_, 2, v_v_179_);
lean_ctor_set(v___x_66_, 1, v_k_178_);
lean_ctor_set(v___x_66_, 0, v___x_183_);
v___x_187_ = v___x_66_;
goto v_reusejp_186_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_k_178_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_v_179_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v___x_185_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v_r_177_);
v___x_187_ = v_reuseFailAlloc_188_;
goto v_reusejp_186_;
}
v_reusejp_186_:
{
return v___x_187_;
}
}
}
}
else
{
lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_194_ = lean_unsigned_to_nat(2u);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_impl_72_);
lean_ctor_set(v___x_66_, 3, v_r_177_);
lean_ctor_set(v___x_66_, 0, v___x_194_);
v___x_196_ = v___x_66_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_197_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_197_, 3, v_r_177_);
lean_ctor_set(v_reuseFailAlloc_197_, 4, v_impl_72_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
}
}
else
{
lean_object* v___x_198_; lean_object* v___x_200_; 
lean_dec(v_v_62_);
lean_dec(v_k_61_);
v___x_198_ = lean_box_uint64(v_k_57_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 2, v_v_58_);
lean_ctor_set(v___x_66_, 1, v___x_198_);
v___x_200_ = v___x_66_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_size_60_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v___x_198_);
lean_ctor_set(v_reuseFailAlloc_201_, 2, v_v_58_);
lean_ctor_set(v_reuseFailAlloc_201_, 3, v_l_63_);
lean_ctor_set(v_reuseFailAlloc_201_, 4, v_r_64_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
else
{
lean_object* v_impl_202_; lean_object* v___x_203_; 
lean_dec(v_size_60_);
v_impl_202_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v_k_57_, v_v_58_, v_l_63_);
v___x_203_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_64_))
{
lean_object* v_size_204_; lean_object* v_size_205_; lean_object* v_k_206_; lean_object* v_v_207_; lean_object* v_l_208_; lean_object* v_r_209_; lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
v_size_204_ = lean_ctor_get(v_r_64_, 0);
v_size_205_ = lean_ctor_get(v_impl_202_, 0);
v_k_206_ = lean_ctor_get(v_impl_202_, 1);
v_v_207_ = lean_ctor_get(v_impl_202_, 2);
v_l_208_ = lean_ctor_get(v_impl_202_, 3);
v_r_209_ = lean_ctor_get(v_impl_202_, 4);
lean_inc(v_r_209_);
v___x_210_ = lean_unsigned_to_nat(3u);
v___x_211_ = lean_nat_mul(v___x_210_, v_size_204_);
v___x_212_ = lean_nat_dec_lt(v___x_211_, v_size_205_);
lean_dec(v___x_211_);
if (v___x_212_ == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_216_; 
lean_dec(v_r_209_);
v___x_213_ = lean_nat_add(v___x_203_, v_size_205_);
v___x_214_ = lean_nat_add(v___x_213_, v_size_204_);
lean_dec(v___x_213_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 3, v_impl_202_);
lean_ctor_set(v___x_66_, 0, v___x_214_);
v___x_216_ = v___x_66_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_217_; 
v_reuseFailAlloc_217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_217_, 0, v___x_214_);
lean_ctor_set(v_reuseFailAlloc_217_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_217_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_217_, 3, v_impl_202_);
lean_ctor_set(v_reuseFailAlloc_217_, 4, v_r_64_);
v___x_216_ = v_reuseFailAlloc_217_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
return v___x_216_;
}
}
else
{
lean_object* v___x_219_; uint8_t v_isShared_220_; uint8_t v_isSharedCheck_274_; 
lean_inc(v_l_208_);
lean_inc(v_v_207_);
lean_inc(v_k_206_);
lean_inc(v_size_205_);
v_isSharedCheck_274_ = !lean_is_exclusive(v_impl_202_);
if (v_isSharedCheck_274_ == 0)
{
lean_object* v_unused_275_; lean_object* v_unused_276_; lean_object* v_unused_277_; lean_object* v_unused_278_; lean_object* v_unused_279_; 
v_unused_275_ = lean_ctor_get(v_impl_202_, 4);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_impl_202_, 3);
lean_dec(v_unused_276_);
v_unused_277_ = lean_ctor_get(v_impl_202_, 2);
lean_dec(v_unused_277_);
v_unused_278_ = lean_ctor_get(v_impl_202_, 1);
lean_dec(v_unused_278_);
v_unused_279_ = lean_ctor_get(v_impl_202_, 0);
lean_dec(v_unused_279_);
v___x_219_ = v_impl_202_;
v_isShared_220_ = v_isSharedCheck_274_;
goto v_resetjp_218_;
}
else
{
lean_dec(v_impl_202_);
v___x_219_ = lean_box(0);
v_isShared_220_ = v_isSharedCheck_274_;
goto v_resetjp_218_;
}
v_resetjp_218_:
{
lean_object* v_size_221_; lean_object* v_size_222_; lean_object* v_k_223_; lean_object* v_v_224_; lean_object* v_l_225_; lean_object* v_r_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v_size_221_ = lean_ctor_get(v_l_208_, 0);
v_size_222_ = lean_ctor_get(v_r_209_, 0);
v_k_223_ = lean_ctor_get(v_r_209_, 1);
v_v_224_ = lean_ctor_get(v_r_209_, 2);
v_l_225_ = lean_ctor_get(v_r_209_, 3);
v_r_226_ = lean_ctor_get(v_r_209_, 4);
v___x_227_ = lean_unsigned_to_nat(2u);
v___x_228_ = lean_nat_mul(v___x_227_, v_size_221_);
v___x_229_ = lean_nat_dec_lt(v_size_222_, v___x_228_);
lean_dec(v___x_228_);
if (v___x_229_ == 0)
{
lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_258_; 
lean_inc(v_r_226_);
lean_inc(v_l_225_);
lean_inc(v_v_224_);
lean_inc(v_k_223_);
v_isSharedCheck_258_ = !lean_is_exclusive(v_r_209_);
if (v_isSharedCheck_258_ == 0)
{
lean_object* v_unused_259_; lean_object* v_unused_260_; lean_object* v_unused_261_; lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_259_ = lean_ctor_get(v_r_209_, 4);
lean_dec(v_unused_259_);
v_unused_260_ = lean_ctor_get(v_r_209_, 3);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_r_209_, 2);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_r_209_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_r_209_, 0);
lean_dec(v_unused_263_);
v___x_231_ = v_r_209_;
v_isShared_232_ = v_isSharedCheck_258_;
goto v_resetjp_230_;
}
else
{
lean_dec(v_r_209_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_258_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___x_246_; lean_object* v___y_248_; 
v___x_233_ = lean_nat_add(v___x_203_, v_size_205_);
lean_dec(v_size_205_);
v___x_234_ = lean_nat_add(v___x_233_, v_size_204_);
lean_dec(v___x_233_);
v___x_246_ = lean_nat_add(v___x_203_, v_size_221_);
if (!lean_is_scalar(v_l_225_))
{
lean_object* v_size_256_; 
v_size_256_ = lean_ctor_get(v_l_225_, 0);
lean_inc(v_size_256_);
v___y_248_ = v_size_256_;
goto v___jp_247_;
}
else
{
lean_object* v___x_257_; 
v___x_257_ = lean_unsigned_to_nat(0u);
v___y_248_ = v___x_257_;
goto v___jp_247_;
}
v___jp_235_:
{
lean_object* v___x_239_; lean_object* v___x_241_; 
v___x_239_ = lean_nat_add(v___y_237_, v___y_238_);
lean_dec(v___y_238_);
lean_dec(v___y_237_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 4, v_r_64_);
lean_ctor_set(v___x_231_, 3, v_r_226_);
lean_ctor_set(v___x_231_, 2, v_v_62_);
lean_ctor_set(v___x_231_, 1, v_k_61_);
lean_ctor_set(v___x_231_, 0, v___x_239_);
v___x_241_ = v___x_231_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v_r_226_);
lean_ctor_set(v_reuseFailAlloc_245_, 4, v_r_64_);
v___x_241_ = v_reuseFailAlloc_245_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
lean_object* v___x_243_; 
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 4, v___x_241_);
lean_ctor_set(v___x_219_, 3, v___y_236_);
lean_ctor_set(v___x_219_, 2, v_v_224_);
lean_ctor_set(v___x_219_, 1, v_k_223_);
lean_ctor_set(v___x_219_, 0, v___x_234_);
v___x_243_ = v___x_219_;
goto v_reusejp_242_;
}
else
{
lean_object* v_reuseFailAlloc_244_; 
v_reuseFailAlloc_244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_244_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_244_, 1, v_k_223_);
lean_ctor_set(v_reuseFailAlloc_244_, 2, v_v_224_);
lean_ctor_set(v_reuseFailAlloc_244_, 3, v___y_236_);
lean_ctor_set(v_reuseFailAlloc_244_, 4, v___x_241_);
v___x_243_ = v_reuseFailAlloc_244_;
goto v_reusejp_242_;
}
v_reusejp_242_:
{
return v___x_243_;
}
}
}
v___jp_247_:
{
lean_object* v___x_249_; lean_object* v___x_251_; 
v___x_249_ = lean_nat_add(v___x_246_, v___y_248_);
lean_dec(v___y_248_);
lean_dec(v___x_246_);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_l_225_);
lean_ctor_set(v___x_66_, 3, v_l_208_);
lean_ctor_set(v___x_66_, 2, v_v_207_);
lean_ctor_set(v___x_66_, 1, v_k_206_);
lean_ctor_set(v___x_66_, 0, v___x_249_);
v___x_251_ = v___x_66_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_249_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_k_206_);
lean_ctor_set(v_reuseFailAlloc_255_, 2, v_v_207_);
lean_ctor_set(v_reuseFailAlloc_255_, 3, v_l_208_);
lean_ctor_set(v_reuseFailAlloc_255_, 4, v_l_225_);
v___x_251_ = v_reuseFailAlloc_255_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_252_; 
v___x_252_ = lean_nat_add(v___x_203_, v_size_204_);
if (!lean_is_scalar(v_r_226_))
{
lean_object* v_size_253_; 
v_size_253_ = lean_ctor_get(v_r_226_, 0);
lean_inc(v_size_253_);
v___y_236_ = v___x_251_;
v___y_237_ = v___x_252_;
v___y_238_ = v_size_253_;
goto v___jp_235_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_unsigned_to_nat(0u);
v___y_236_ = v___x_251_;
v___y_237_ = v___x_252_;
v___y_238_ = v___x_254_;
goto v___jp_235_;
}
}
}
}
}
else
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_269_; 
v___x_264_ = lean_nat_add(v___x_203_, v_size_205_);
lean_dec(v_size_205_);
v___x_265_ = lean_nat_add(v___x_264_, v_size_204_);
lean_dec(v___x_264_);
v___x_266_ = lean_nat_add(v___x_203_, v_size_204_);
v___x_267_ = lean_nat_add(v___x_266_, v_size_222_);
lean_dec(v___x_266_);
if (v_isShared_220_ == 0)
{
lean_ctor_set(v___x_219_, 4, v_r_64_);
lean_ctor_set(v___x_219_, 3, v_r_209_);
lean_ctor_set(v___x_219_, 2, v_v_62_);
lean_ctor_set(v___x_219_, 1, v_k_61_);
lean_ctor_set(v___x_219_, 0, v___x_267_);
v___x_269_ = v___x_219_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v___x_267_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_273_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_273_, 3, v_r_209_);
lean_ctor_set(v_reuseFailAlloc_273_, 4, v_r_64_);
v___x_269_ = v_reuseFailAlloc_273_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
lean_object* v___x_271_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v___x_269_);
lean_ctor_set(v___x_66_, 3, v_l_208_);
lean_ctor_set(v___x_66_, 2, v_v_207_);
lean_ctor_set(v___x_66_, 1, v_k_206_);
lean_ctor_set(v___x_66_, 0, v___x_265_);
v___x_271_ = v___x_66_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_206_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_207_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_l_208_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v___x_269_);
v___x_271_ = v_reuseFailAlloc_272_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
return v___x_271_;
}
}
}
}
}
}
else
{
lean_object* v_l_280_; 
v_l_280_ = lean_ctor_get(v_impl_202_, 3);
if (!lean_is_scalar(v_l_280_))
{
lean_object* v_r_281_; lean_object* v_k_282_; lean_object* v_v_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_294_; 
lean_inc_ref(v_l_280_);
v_r_281_ = lean_ctor_get(v_impl_202_, 4);
v_k_282_ = lean_ctor_get(v_impl_202_, 1);
v_v_283_ = lean_ctor_get(v_impl_202_, 2);
v_isSharedCheck_294_ = !lean_is_exclusive(v_impl_202_);
if (v_isSharedCheck_294_ == 0)
{
lean_object* v_unused_295_; lean_object* v_unused_296_; 
v_unused_295_ = lean_ctor_get(v_impl_202_, 3);
lean_dec(v_unused_295_);
v_unused_296_ = lean_ctor_get(v_impl_202_, 0);
lean_dec(v_unused_296_);
v___x_285_ = v_impl_202_;
v_isShared_286_ = v_isSharedCheck_294_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_r_281_);
lean_inc(v_v_283_);
lean_inc(v_k_282_);
lean_dec(v_impl_202_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_294_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_281_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 3, v_r_281_);
lean_ctor_set(v___x_285_, 2, v_v_62_);
lean_ctor_set(v___x_285_, 1, v_k_61_);
lean_ctor_set(v___x_285_, 0, v___x_203_);
v___x_289_ = v___x_285_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_r_281_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_r_281_);
v___x_289_ = v_reuseFailAlloc_293_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_291_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v___x_289_);
lean_ctor_set(v___x_66_, 3, v_l_280_);
lean_ctor_set(v___x_66_, 2, v_v_283_);
lean_ctor_set(v___x_66_, 1, v_k_282_);
lean_ctor_set(v___x_66_, 0, v___x_287_);
v___x_291_ = v___x_66_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v_k_282_);
lean_ctor_set(v_reuseFailAlloc_292_, 2, v_v_283_);
lean_ctor_set(v_reuseFailAlloc_292_, 3, v_l_280_);
lean_ctor_set(v_reuseFailAlloc_292_, 4, v___x_289_);
v___x_291_ = v_reuseFailAlloc_292_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
return v___x_291_;
}
}
}
}
else
{
lean_object* v_r_297_; 
v_r_297_ = lean_ctor_get(v_impl_202_, 4);
lean_inc(v_r_297_);
if (!lean_is_scalar(v_r_297_))
{
lean_object* v_k_298_; lean_object* v_v_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_322_; 
lean_inc(v_l_280_);
v_k_298_ = lean_ctor_get(v_impl_202_, 1);
v_v_299_ = lean_ctor_get(v_impl_202_, 2);
v_isSharedCheck_322_ = !lean_is_exclusive(v_impl_202_);
if (v_isSharedCheck_322_ == 0)
{
lean_object* v_unused_323_; lean_object* v_unused_324_; lean_object* v_unused_325_; 
v_unused_323_ = lean_ctor_get(v_impl_202_, 4);
lean_dec(v_unused_323_);
v_unused_324_ = lean_ctor_get(v_impl_202_, 3);
lean_dec(v_unused_324_);
v_unused_325_ = lean_ctor_get(v_impl_202_, 0);
lean_dec(v_unused_325_);
v___x_301_ = v_impl_202_;
v_isShared_302_ = v_isSharedCheck_322_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_v_299_);
lean_inc(v_k_298_);
lean_dec(v_impl_202_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_322_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v_k_303_; lean_object* v_v_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_318_; 
v_k_303_ = lean_ctor_get(v_r_297_, 1);
v_v_304_ = lean_ctor_get(v_r_297_, 2);
v_isSharedCheck_318_ = !lean_is_exclusive(v_r_297_);
if (v_isSharedCheck_318_ == 0)
{
lean_object* v_unused_319_; lean_object* v_unused_320_; lean_object* v_unused_321_; 
v_unused_319_ = lean_ctor_get(v_r_297_, 4);
lean_dec(v_unused_319_);
v_unused_320_ = lean_ctor_get(v_r_297_, 3);
lean_dec(v_unused_320_);
v_unused_321_ = lean_ctor_get(v_r_297_, 0);
lean_dec(v_unused_321_);
v___x_306_ = v_r_297_;
v_isShared_307_ = v_isSharedCheck_318_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_v_304_);
lean_inc(v_k_303_);
lean_dec(v_r_297_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_318_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_308_ = lean_unsigned_to_nat(3u);
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 4, v_l_280_);
lean_ctor_set(v___x_306_, 3, v_l_280_);
lean_ctor_set(v___x_306_, 2, v_v_299_);
lean_ctor_set(v___x_306_, 1, v_k_298_);
lean_ctor_set(v___x_306_, 0, v___x_203_);
v___x_310_ = v___x_306_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_317_, 1, v_k_298_);
lean_ctor_set(v_reuseFailAlloc_317_, 2, v_v_299_);
lean_ctor_set(v_reuseFailAlloc_317_, 3, v_l_280_);
lean_ctor_set(v_reuseFailAlloc_317_, 4, v_l_280_);
v___x_310_ = v_reuseFailAlloc_317_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
lean_object* v___x_312_; 
if (v_isShared_302_ == 0)
{
lean_ctor_set(v___x_301_, 4, v_l_280_);
lean_ctor_set(v___x_301_, 2, v_v_62_);
lean_ctor_set(v___x_301_, 1, v_k_61_);
lean_ctor_set(v___x_301_, 0, v___x_203_);
v___x_312_ = v___x_301_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_203_);
lean_ctor_set(v_reuseFailAlloc_316_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_316_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_316_, 3, v_l_280_);
lean_ctor_set(v_reuseFailAlloc_316_, 4, v_l_280_);
v___x_312_ = v_reuseFailAlloc_316_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_314_; 
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v___x_312_);
lean_ctor_set(v___x_66_, 3, v___x_310_);
lean_ctor_set(v___x_66_, 2, v_v_304_);
lean_ctor_set(v___x_66_, 1, v_k_303_);
lean_ctor_set(v___x_66_, 0, v___x_308_);
v___x_314_ = v___x_66_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v___x_308_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_k_303_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_v_304_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v___x_310_);
lean_ctor_set(v_reuseFailAlloc_315_, 4, v___x_312_);
v___x_314_ = v_reuseFailAlloc_315_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
return v___x_314_;
}
}
}
}
}
}
else
{
lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_326_ = lean_unsigned_to_nat(2u);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_r_297_);
lean_ctor_set(v___x_66_, 3, v_impl_202_);
lean_ctor_set(v___x_66_, 0, v___x_326_);
v___x_328_ = v___x_66_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_326_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_k_61_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v_v_62_);
lean_ctor_set(v_reuseFailAlloc_329_, 3, v_impl_202_);
lean_ctor_set(v_reuseFailAlloc_329_, 4, v_r_297_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_331_ = lean_unsigned_to_nat(1u);
v___x_332_ = lean_box_uint64(v_k_57_);
v___x_333_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_333_, 0, v___x_331_);
lean_ctor_set(v___x_333_, 1, v___x_332_);
lean_ctor_set(v___x_333_, 2, v_v_58_);
lean_ctor_set(v___x_333_, 3, v_t_59_);
lean_ctor_set(v___x_333_, 4, v_t_59_);
return v___x_333_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg___boxed(lean_object* v_k_334_, lean_object* v_v_335_, lean_object* v_t_336_){
_start:
{
uint64_t v_k_boxed_337_; lean_object* v_res_338_; 
v_k_boxed_337_ = lean_unbox_uint64(v_k_334_);
lean_dec_ref(v_k_334_);
v_res_338_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v_k_boxed_337_, v_v_335_, v_t_336_);
return v_res_338_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_addBuiltinModule(lean_object* v_id_339_, lean_object* v_m_340_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; uint64_t v_javascriptHash_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; uint8_t v_tag_348_; 
v___x_342_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef;
v___x_343_ = lean_st_ref_take(v___x_342_);
v_javascriptHash_344_ = lean_ctor_get_uint64(v_m_340_, sizeof(void*)*1);
v___x_345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_345_, 0, v_id_339_);
lean_ctor_set(v___x_345_, 1, v_m_340_);
v___x_346_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v_javascriptHash_344_, v___x_345_, v___x_343_);
v___x_347_ = lean_st_ref_put(v___x_342_, v___x_346_);
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_347_, v_tag_348_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addBuiltinModule___boxed(lean_object* v_id_349_, lean_object* v_m_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l_Lean_Widget_addBuiltinModule(v_id_349_, v_m_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0(lean_object* v_00_u03b2_353_, uint64_t v_k_354_, lean_object* v_v_355_, lean_object* v_t_356_, lean_object* v_hl_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v_k_354_, v_v_355_, v_t_356_);
return v___x_358_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___boxed(lean_object* v_00_u03b2_359_, lean_object* v_k_360_, lean_object* v_v_361_, lean_object* v_t_362_, lean_object* v_hl_363_){
_start:
{
uint64_t v_k_boxed_364_; lean_object* v_res_365_; 
v_k_boxed_364_ = lean_unbox_uint64(v_k_360_);
lean_dec_ref(v_k_360_);
v_res_365_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0(v_00_u03b2_359_, v_k_boxed_364_, v_v_361_, v_t_362_, v_hl_363_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object* v_s_366_, lean_object* v_n_367_){
_start:
{
lean_object* v_fst_368_; lean_object* v_snd_369_; uint64_t v___x_370_; lean_object* v___x_371_; 
v_fst_368_ = lean_ctor_get(v_n_367_, 0);
lean_inc(v_fst_368_);
v_snd_369_ = lean_ctor_get(v_n_367_, 1);
lean_inc(v_snd_369_);
lean_dec_ref(v_n_367_);
v___x_370_ = lean_unbox_uint64(v_fst_368_);
lean_dec(v_fst_368_);
v___x_371_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v___x_370_, v_snd_369_, v_s_366_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object* v_es_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = lean_array_mk(v_es_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_374_, size_t v_i_375_, size_t v_stop_376_, lean_object* v_b_377_){
_start:
{
uint8_t v___x_378_; 
v___x_378_ = lean_usize_dec_eq(v_i_375_, v_stop_376_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; lean_object* v_fst_380_; lean_object* v_snd_381_; uint64_t v___x_382_; lean_object* v___x_383_; size_t v___x_384_; size_t v___x_385_; 
v___x_379_ = lean_array_uget_borrowed(v_as_374_, v_i_375_);
v_fst_380_ = lean_ctor_get(v___x_379_, 0);
v_snd_381_ = lean_ctor_get(v___x_379_, 1);
v___x_382_ = lean_unbox_uint64(v_fst_380_);
lean_inc(v_snd_381_);
v___x_383_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v___x_382_, v_snd_381_, v_b_377_);
v___x_384_ = ((size_t)1ULL);
v___x_385_ = lean_usize_add(v_i_375_, v___x_384_);
v_i_375_ = v___x_385_;
v_b_377_ = v___x_383_;
goto _start;
}
else
{
return v_b_377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_387_, lean_object* v_i_388_, lean_object* v_stop_389_, lean_object* v_b_390_){
_start:
{
size_t v_i_boxed_391_; size_t v_stop_boxed_392_; lean_object* v_res_393_; 
v_i_boxed_391_ = lean_unbox_usize(v_i_388_);
lean_dec(v_i_388_);
v_stop_boxed_392_ = lean_unbox_usize(v_stop_389_);
lean_dec(v_stop_389_);
v_res_393_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0(v_as_387_, v_i_boxed_391_, v_stop_boxed_392_, v_b_390_);
lean_dec_ref(v_as_387_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0(lean_object* v_as_394_, size_t v_i_395_, size_t v_stop_396_, lean_object* v_b_397_){
_start:
{
uint8_t v___x_398_; 
v___x_398_ = lean_usize_dec_eq(v_i_395_, v_stop_396_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; lean_object* v_fst_400_; lean_object* v_snd_401_; uint64_t v___x_402_; lean_object* v___x_403_; size_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; 
v___x_399_ = lean_array_uget_borrowed(v_as_394_, v_i_395_);
v_fst_400_ = lean_ctor_get(v___x_399_, 0);
v_snd_401_ = lean_ctor_get(v___x_399_, 1);
v___x_402_ = lean_unbox_uint64(v_fst_400_);
lean_inc(v_snd_401_);
v___x_403_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v___x_402_, v_snd_401_, v_b_397_);
v___x_404_ = ((size_t)1ULL);
v___x_405_ = lean_usize_add(v_i_395_, v___x_404_);
v___x_406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0_spec__0(v_as_394_, v___x_405_, v_stop_396_, v___x_403_);
return v___x_406_;
}
else
{
return v_b_397_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0___boxed(lean_object* v_as_407_, lean_object* v_i_408_, lean_object* v_stop_409_, lean_object* v_b_410_){
_start:
{
size_t v_i_boxed_411_; size_t v_stop_boxed_412_; lean_object* v_res_413_; 
v_i_boxed_411_ = lean_unbox_usize(v_i_408_);
lean_dec(v_i_408_);
v_stop_boxed_412_ = lean_unbox_usize(v_stop_409_);
lean_dec(v_stop_409_);
v_res_413_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0(v_as_407_, v_i_boxed_411_, v_stop_boxed_412_, v_b_410_);
lean_dec_ref(v_as_407_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1(lean_object* v_as_414_, size_t v_i_415_, size_t v_stop_416_, lean_object* v_b_417_){
_start:
{
lean_object* v___y_419_; uint8_t v___x_423_; 
v___x_423_ = lean_usize_dec_eq(v_i_415_, v_stop_416_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v___x_427_; 
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_array_uget_borrowed(v_as_414_, v_i_415_);
v___x_426_ = lean_array_get_size(v___x_425_);
v___x_427_ = lean_nat_dec_lt(v___x_424_, v___x_426_);
if (v___x_427_ == 0)
{
v___y_419_ = v_b_417_;
goto v___jp_418_;
}
else
{
size_t v___x_428_; size_t v___x_429_; lean_object* v___x_430_; 
v___x_428_ = ((size_t)0ULL);
v___x_429_ = lean_usize_of_nat(v___x_426_);
v___x_430_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__0(v___x_425_, v___x_428_, v___x_429_, v_b_417_);
v___y_419_ = v___x_430_;
goto v___jp_418_;
}
}
else
{
return v_b_417_;
}
v___jp_418_:
{
size_t v___x_420_; size_t v___x_421_; 
v___x_420_ = ((size_t)1ULL);
v___x_421_ = lean_usize_add(v_i_415_, v___x_420_);
v_i_415_ = v___x_421_;
v_b_417_ = v___y_419_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1___boxed(lean_object* v_as_431_, lean_object* v_i_432_, lean_object* v_stop_433_, lean_object* v_b_434_){
_start:
{
size_t v_i_boxed_435_; size_t v_stop_boxed_436_; lean_object* v_res_437_; 
v_i_boxed_435_ = lean_unbox_usize(v_i_432_);
lean_dec(v_i_432_);
v_stop_boxed_436_ = lean_unbox_usize(v_stop_433_);
lean_dec(v_stop_433_);
v_res_437_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1(v_as_431_, v_i_boxed_435_, v_stop_boxed_436_, v_b_434_);
lean_dec_ref(v_as_431_);
return v_res_437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(lean_object* v___x_438_, lean_object* v_xss_439_){
_start:
{
lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_440_ = lean_box(1);
v___x_441_ = lean_array_get_size(v_xss_439_);
v___x_442_ = lean_nat_dec_lt(v___x_438_, v___x_441_);
if (v___x_442_ == 0)
{
return v___x_440_;
}
else
{
size_t v___x_443_; size_t v___x_444_; lean_object* v___x_445_; 
v___x_443_ = ((size_t)0ULL);
v___x_444_ = lean_usize_of_nat(v___x_441_);
v___x_445_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2__spec__1(v_xss_439_, v___x_443_, v___x_444_, v___x_440_);
return v___x_445_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed(lean_object* v___x_446_, lean_object* v_xss_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(v___x_446_, v_xss_447_);
lean_dec_ref(v_xss_447_);
lean_dec(v___x_446_);
return v_res_448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__14_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_));
return l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_489_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed(lean_object* v_a_492_){
_start:
{
lean_object* v_res_493_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2_();
v_res_493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_493_, 0, _res.v0);
}
return v_res_493_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_494_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0);
v___x_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg(){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__1);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___boxed(lean_object* v___dummy_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg();
return v_res_500_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0(void){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg();
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6(lean_object* v_00_u03b2_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object* v_stx_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v_stx_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v_stx_508_);
lean_dec(v_stx_508_);
return v_res_509_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_510_; lean_object* v___x_511_; 
v___x_510_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0);
v___x_511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
return v___x_511_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_512_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_513_ = lean_unsigned_to_nat(0u);
v___x_514_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
lean_ctor_set(v___x_514_, 2, v___x_513_);
lean_ctor_set(v___x_514_, 3, v___x_513_);
lean_ctor_set(v___x_514_, 4, v___x_512_);
lean_ctor_set(v___x_514_, 5, v___x_512_);
lean_ctor_set(v___x_514_, 6, v___x_512_);
lean_ctor_set(v___x_514_, 7, v___x_512_);
lean_ctor_set(v___x_514_, 8, v___x_512_);
lean_ctor_set(v___x_514_, 9, v___x_512_);
lean_ctor_set(v___x_514_, 10, v___x_512_);
return v___x_514_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_515_ = lean_unsigned_to_nat(32u);
v___x_516_ = lean_mk_empty_array_with_capacity(v___x_515_);
v___x_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
return v___x_517_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_518_ = ((size_t)5ULL);
v___x_519_ = lean_unsigned_to_nat(0u);
v___x_520_ = lean_unsigned_to_nat(32u);
v___x_521_ = lean_mk_empty_array_with_capacity(v___x_520_);
v___x_522_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__2);
v___x_523_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_523_, 0, v___x_522_);
lean_ctor_set(v___x_523_, 1, v___x_521_);
lean_ctor_set(v___x_523_, 2, v___x_519_);
lean_ctor_set(v___x_523_, 3, v___x_519_);
lean_ctor_set_usize(v___x_523_, 4, v___x_518_);
return v___x_523_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_524_ = lean_box(1);
v___x_525_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_526_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__0);
v___x_527_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_527_, 0, v___x_526_);
lean_ctor_set(v___x_527_, 1, v___x_525_);
lean_ctor_set(v___x_527_, 2, v___x_524_);
return v___x_527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
lean_object* v___x_532_; lean_object* v_toCold_533_; lean_object* v_env_534_; lean_object* v_options_535_; uint8_t v___x_536_; lean_object* v_env_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v_tag_542_; 
v___x_532_ = lean_st_ref_get(v___y_530_);
v_toCold_533_ = lean_ctor_get(v___y_529_, 0);
v_env_534_ = lean_ctor_get(v___x_532_, 0);
lean_inc_ref(v_env_534_);
lean_dec(v___x_532_);
v_options_535_ = lean_ctor_get(v_toCold_533_, 2);
v___x_536_ = 0;
v_env_537_ = l_Lean_Environment_setRecordingDeps(v_env_534_, v___x_536_);
v___x_538_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__1);
v___x_539_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__4);
lean_inc_ref(v_options_535_);
v___x_540_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_540_, 0, v_env_537_);
lean_ctor_set(v___x_540_, 1, v___x_538_);
lean_ctor_set(v___x_540_, 2, v___x_539_);
lean_ctor_set(v___x_540_, 3, v_options_535_);
v___x_541_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v_msgData_528_);
v_tag_542_ = 0;
struct lean_results_1 _res = {v___x_541_, v_tag_542_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_res_547_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0(v_msgData_543_, v___y_544_, v___y_545_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
lean_object* v_ref_552_; lean_object* v___y_553_; uint8_t v___y_554_; lean_object* v___x_555_; uint8_t v_tag_556_; 
v_ref_552_ = lean_ctor_get(v___y_549_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0(v_msg_548_, v___y_549_, v___y_550_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
lean_inc(v_ref_552_);
v___x_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_555_, 0, v_ref_552_);
lean_ctor_set(v___x_555_, 1, v___y_553_);
v_tag_556_ = 1;
struct lean_results_1 _res = {v___x_555_, v_tag_556_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(v_msg_557_, v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
return v_res_561_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_564_ = l_Lean_stringToMessageData(v___x_563_);
return v___x_564_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_566_; lean_object* v___x_567_; 
v___x_566_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_567_ = l_Lean_stringToMessageData(v___x_566_);
return v___x_567_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object* v_name_568_, lean_object* v_decl_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_573_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_574_ = l_Lean_MessageData_ofName(v_name_568_);
v___x_575_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_573_);
lean_ctor_set(v___x_575_, 1, v___x_574_);
v___x_576_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_575_);
lean_ctor_set(v___x_577_, 1, v___x_576_);
return l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(v___x_577_, v___y_570_, v___y_571_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v_name_580_, lean_object* v_decl_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v_name_580_, v_decl_581_, v___y_582_, v___y_583_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v_decl_581_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object* v_addEntryFn_586_, lean_object* v___x_587_, lean_object* v_s_588_){
_start:
{
lean_object* v_importedEntries_589_; lean_object* v_state_590_; lean_object* v___x_592_; uint8_t v_isShared_593_; uint8_t v_isSharedCheck_598_; 
v_importedEntries_589_ = lean_ctor_get(v_s_588_, 0);
v_state_590_ = lean_ctor_get(v_s_588_, 1);
v_isSharedCheck_598_ = !lean_is_exclusive(v_s_588_);
if (v_isSharedCheck_598_ == 0)
{
v___x_592_ = v_s_588_;
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
else
{
lean_inc(v_state_590_);
lean_inc(v_importedEntries_589_);
lean_dec(v_s_588_);
v___x_592_ = lean_box(0);
v_isShared_593_ = v_isSharedCheck_598_;
goto v_resetjp_591_;
}
v_resetjp_591_:
{
lean_object* v_state_594_; lean_object* v___x_596_; 
v_state_594_ = lean_apply_2(v_addEntryFn_586_, v_state_590_, v___x_587_);
if (v_isShared_593_ == 0)
{
lean_ctor_set(v___x_592_, 1, v_state_594_);
v___x_596_ = v___x_592_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_importedEntries_589_);
lean_ctor_set(v_reuseFailAlloc_597_, 1, v_state_594_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(lean_object* v_t_599_, uint64_t v_k_600_){
_start:
{
if (!lean_is_scalar(v_t_599_))
{
lean_object* v_k_601_; lean_object* v_v_602_; lean_object* v_l_603_; lean_object* v_r_604_; uint64_t v___x_605_; uint8_t v___x_606_; 
v_k_601_ = lean_ctor_get(v_t_599_, 1);
v_v_602_ = lean_ctor_get(v_t_599_, 2);
v_l_603_ = lean_ctor_get(v_t_599_, 3);
v_r_604_ = lean_ctor_get(v_t_599_, 4);
v___x_605_ = lean_unbox_uint64(v_k_601_);
v___x_606_ = lean_uint64_dec_lt(v_k_600_, v___x_605_);
if (v___x_606_ == 0)
{
uint64_t v___x_607_; uint8_t v___x_608_; 
v___x_607_ = lean_unbox_uint64(v_k_601_);
v___x_608_ = lean_uint64_dec_eq(v_k_600_, v___x_607_);
if (v___x_608_ == 0)
{
v_t_599_ = v_r_604_;
goto _start;
}
else
{
lean_object* v___x_610_; 
lean_inc(v_v_602_);
v___x_610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_610_, 0, v_v_602_);
return v___x_610_;
}
}
else
{
v_t_599_ = v_l_603_;
goto _start;
}
}
else
{
lean_object* v___x_612_; 
v___x_612_ = lean_box(0);
return v___x_612_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg___boxed(lean_object* v_t_613_, lean_object* v_k_614_){
_start:
{
uint64_t v_k_boxed_615_; lean_object* v_res_616_; 
v_k_boxed_615_ = lean_unbox_uint64(v_k_614_);
lean_dec_ref(v_k_614_);
v_res_616_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v_t_613_, v_k_boxed_615_);
lean_dec(v_t_613_);
return v_res_616_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; 
v___x_617_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0);
v___x_618_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
return v___x_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg(){
_start:
{
lean_object* v___x_620_; 
v___x_620_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___closed__0);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg___boxed(lean_object* v___dummy_621_){
_start:
{
lean_object* v_res_622_; 
v_res_622_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg();
return v_res_622_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_623_; lean_object* v___x_624_; 
v___x_623_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0);
v___x_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_624_, 0, v___x_623_);
return v___x_624_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
return v___x_626_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8___redArg();
return v___x_627_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
return v___x_629_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_unsigned_to_nat(0u);
v___x_631_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0);
v___x_632_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_631_);
lean_ctor_set(v___x_632_, 2, v___x_630_);
return v___x_632_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0);
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v___x_633_);
lean_ctor_set(v___x_634_, 1, v___x_633_);
return v___x_634_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; 
v___x_635_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0);
v___x_636_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5);
v___x_637_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__4);
v___x_638_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__3);
v___x_639_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__0);
v___x_640_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2);
v___x_641_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_641_, 0, v___x_640_);
lean_ctor_set(v___x_641_, 1, v___x_639_);
lean_ctor_set(v___x_641_, 2, v___x_638_);
lean_ctor_set(v___x_641_, 3, v___x_639_);
lean_ctor_set(v___x_641_, 4, v___x_639_);
lean_ctor_set(v___x_641_, 5, v___x_639_);
lean_ctor_set(v___x_641_, 6, v___x_637_);
lean_ctor_set(v___x_641_, 7, v___x_636_);
lean_ctor_set(v___x_641_, 8, v___x_635_);
return v___x_641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(lean_object* v_env_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
lean_object* v___x_646_; lean_object* v_nextMacroScope_647_; lean_object* v_ngen_648_; lean_object* v_auxDeclNGen_649_; lean_object* v_traceState_650_; lean_object* v_recordedDeps_651_; lean_object* v_messages_652_; lean_object* v_infoState_653_; lean_object* v_snapshotTasks_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_680_; 
v___x_646_ = lean_st_ref_take(v___y_644_);
v_nextMacroScope_647_ = lean_ctor_get(v___x_646_, 1);
v_ngen_648_ = lean_ctor_get(v___x_646_, 2);
v_auxDeclNGen_649_ = lean_ctor_get(v___x_646_, 3);
v_traceState_650_ = lean_ctor_get(v___x_646_, 4);
v_recordedDeps_651_ = lean_ctor_get(v___x_646_, 6);
v_messages_652_ = lean_ctor_get(v___x_646_, 7);
v_infoState_653_ = lean_ctor_get(v___x_646_, 8);
v_snapshotTasks_654_ = lean_ctor_get(v___x_646_, 9);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_646_);
if (v_isSharedCheck_680_ == 0)
{
lean_object* v_unused_681_; lean_object* v_unused_682_; 
v_unused_681_ = lean_ctor_get(v___x_646_, 5);
lean_dec(v_unused_681_);
v_unused_682_ = lean_ctor_get(v___x_646_, 0);
lean_dec(v_unused_682_);
v___x_656_ = v___x_646_;
v_isShared_657_ = v_isSharedCheck_680_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_snapshotTasks_654_);
lean_inc(v_infoState_653_);
lean_inc(v_messages_652_);
lean_inc(v_recordedDeps_651_);
lean_inc(v_traceState_650_);
lean_inc(v_auxDeclNGen_649_);
lean_inc(v_ngen_648_);
lean_inc(v_nextMacroScope_647_);
lean_dec(v___x_646_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_680_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_658_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1);
if (v_isShared_657_ == 0)
{
lean_ctor_set(v___x_656_, 5, v___x_658_);
lean_ctor_set(v___x_656_, 0, v_env_642_);
v___x_660_ = v___x_656_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_env_642_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_nextMacroScope_647_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_ngen_648_);
lean_ctor_set(v_reuseFailAlloc_679_, 3, v_auxDeclNGen_649_);
lean_ctor_set(v_reuseFailAlloc_679_, 4, v_traceState_650_);
lean_ctor_set(v_reuseFailAlloc_679_, 5, v___x_658_);
lean_ctor_set(v_reuseFailAlloc_679_, 6, v_recordedDeps_651_);
lean_ctor_set(v_reuseFailAlloc_679_, 7, v_messages_652_);
lean_ctor_set(v_reuseFailAlloc_679_, 8, v_infoState_653_);
lean_ctor_set(v_reuseFailAlloc_679_, 9, v_snapshotTasks_654_);
v___x_660_ = v_reuseFailAlloc_679_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v_mctx_663_; lean_object* v_zetaDeltaFVarIds_664_; lean_object* v_postponed_665_; lean_object* v_diag_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_677_; 
v___x_661_ = lean_st_ref_put(v___y_644_, v___x_660_);
v___x_662_ = lean_st_ref_take(v___y_643_);
v_mctx_663_ = lean_ctor_get(v___x_662_, 0);
v_zetaDeltaFVarIds_664_ = lean_ctor_get(v___x_662_, 2);
v_postponed_665_ = lean_ctor_get(v___x_662_, 3);
v_diag_666_ = lean_ctor_get(v___x_662_, 4);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_662_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; 
v_unused_678_ = lean_ctor_get(v___x_662_, 1);
lean_dec(v_unused_678_);
v___x_668_ = v___x_662_;
v_isShared_669_ = v_isSharedCheck_677_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_diag_666_);
lean_inc(v_postponed_665_);
lean_inc(v_zetaDeltaFVarIds_664_);
lean_inc(v_mctx_663_);
lean_dec(v___x_662_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_677_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_673_; 
v___x_670_ = lean_box(0);
v___x_671_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v___x_671_);
v___x_673_ = v___x_668_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_mctx_663_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v___x_671_);
lean_ctor_set(v_reuseFailAlloc_676_, 2, v_zetaDeltaFVarIds_664_);
lean_ctor_set(v_reuseFailAlloc_676_, 3, v_postponed_665_);
lean_ctor_set(v_reuseFailAlloc_676_, 4, v_diag_666_);
v___x_673_ = v_reuseFailAlloc_676_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
lean_object* v___x_674_; uint8_t v_tag_675_; 
v___x_674_ = lean_st_ref_put(v___y_643_, v___x_673_);
v_tag_675_ = 0;
struct lean_results_1 _res = {v___x_670_, v_tag_675_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_env_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v_res_687_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(v_env_683_, v___y_684_, v___y_685_);
v_res_687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_687_, 0, _res.v0);
}
lean_dec(v___y_685_);
lean_dec(v___y_684_);
return v_res_687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9(lean_object* v_msgData_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_){
_start:
{
lean_object* v___x_694_; lean_object* v_env_695_; uint8_t v___x_696_; lean_object* v_env_697_; lean_object* v___x_698_; lean_object* v_toCold_699_; lean_object* v_mctx_700_; lean_object* v_lctx_701_; lean_object* v_options_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v_tag_705_; 
v___x_694_ = lean_st_ref_get(v___y_692_);
v_env_695_ = lean_ctor_get(v___x_694_, 0);
lean_inc_ref(v_env_695_);
lean_dec(v___x_694_);
v___x_696_ = 0;
v_env_697_ = l_Lean_Environment_setRecordingDeps(v_env_695_, v___x_696_);
v___x_698_ = lean_st_ref_get(v___y_690_);
v_toCold_699_ = lean_ctor_get(v___y_691_, 0);
v_mctx_700_ = lean_ctor_get(v___x_698_, 0);
lean_inc_ref(v_mctx_700_);
lean_dec(v___x_698_);
v_lctx_701_ = lean_ctor_get(v___y_689_, 2);
v_options_702_ = lean_ctor_get(v_toCold_699_, 2);
lean_inc_ref(v_options_702_);
lean_inc_ref(v_lctx_701_);
v___x_703_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_703_, 0, v_env_697_);
lean_ctor_set(v___x_703_, 1, v_mctx_700_);
lean_ctor_set(v___x_703_, 2, v_lctx_701_);
lean_ctor_set(v___x_703_, 3, v_options_702_);
v___x_704_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
lean_ctor_set(v___x_704_, 1, v_msgData_688_);
v_tag_705_ = 0;
struct lean_results_1 _res = {v___x_704_, v_tag_705_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9___boxed(lean_object* v_msgData_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9(v_msgData_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v_res_712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_712_, 0, _res.v0);
}
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(lean_object* v_msg_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_ref_719_; lean_object* v___y_720_; uint8_t v___y_721_; lean_object* v___x_722_; uint8_t v_tag_723_; 
v_ref_719_ = lean_ctor_get(v___y_716_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9(v_msg_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
lean_inc(v_ref_719_);
v___x_722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_722_, 0, v_ref_719_);
lean_ctor_set(v___x_722_, 1, v___y_720_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___x_722_, v_tag_723_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg___boxed(lean_object* v_msg_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_){
_start:
{
lean_object* v_res_730_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(v_msg_724_, v___y_725_, v___y_726_, v___y_727_, v___y_728_);
v_res_730_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_730_, 0, _res.v0);
}
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
return v_res_730_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__0));
v___x_733_ = l_Lean_stringToMessageData(v___x_732_);
return v___x_733_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_735_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__2));
v___x_736_ = l_Lean_stringToMessageData(v___x_735_);
return v___x_736_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__4));
v___x_739_ = l_Lean_stringToMessageData(v___x_738_);
return v___x_739_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg(lean_object* v_name_743_, uint8_t v_kind_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___y_756_; 
v___x_750_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__1);
v___x_751_ = l_Lean_MessageData_ofName(v_name_743_);
v___x_752_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_752_, 0, v___x_750_);
lean_ctor_set(v___x_752_, 1, v___x_751_);
v___x_753_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__3);
v___x_754_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_754_, 0, v___x_752_);
lean_ctor_set(v___x_754_, 1, v___x_753_);
switch(v_kind_744_)
{
case 0:
{
lean_object* v___x_764_; 
v___x_764_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__6));
v___y_756_ = v___x_764_;
goto v___jp_755_;
}
case 1:
{
lean_object* v___x_765_; 
v___x_765_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__7));
v___y_756_ = v___x_765_;
goto v___jp_755_;
}
case 2:
{
lean_object* v___x_766_; 
v___x_766_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__8));
v___y_756_ = v___x_766_;
goto v___jp_755_;
}
default: LEAN_UNREACHABLE();
}
v___jp_755_:
{
lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
lean_inc_ref(v___y_756_);
v___x_757_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_757_, 0, v___y_756_);
v___x_758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
v___x_759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_754_);
lean_ctor_set(v___x_759_, 1, v___x_758_);
v___x_760_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___closed__5);
v___x_761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_761_, 0, v___x_759_);
lean_ctor_set(v___x_761_, 1, v___x_760_);
return l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(v___x_761_, v___y_745_, v___y_746_, v___y_747_, v___y_748_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg___boxed(lean_object* v_name_767_, lean_object* v_kind_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_){
_start:
{
uint8_t v_kind_boxed_774_; lean_object* v_res_775_; 
v_kind_boxed_774_ = lean_unbox(v_kind_768_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg(v_name_767_, v_kind_boxed_774_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
v_res_775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_775_, 0, _res.v0);
}
lean_dec(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
return v_res_775_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11(lean_object* v_opts_776_, lean_object* v_opt_777_){
_start:
{
lean_object* v_name_778_; lean_object* v_defValue_779_; lean_object* v_map_780_; lean_object* v___x_781_; 
v_name_778_ = lean_ctor_get(v_opt_777_, 0);
v_defValue_779_ = lean_ctor_get(v_opt_777_, 1);
v_map_780_ = lean_ctor_get(v_opts_776_, 0);
v___x_781_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_780_, v_name_778_);
if (!lean_is_scalar(v___x_781_))
{
lean_object* v_val_783_; 
v_val_783_ = lean_ctor_get(v___x_781_, 0);
lean_inc(v_val_783_);
lean_dec_ref_known(v___x_781_, 1);
if (lean_obj_tag(v_val_783_) == 1)
{
uint8_t v_v_784_; 
v_v_784_ = lean_ctor_get_uint8(v_val_783_, 0);
lean_dec_ref_known(v_val_783_, 0);
return v_v_784_;
}
else
{
uint8_t v___x_785_; 
lean_dec(v_val_783_);
v___x_785_ = lean_unbox(v_defValue_779_);
return v___x_785_;
}
}
else
{
uint8_t v___x_782_; 
v___x_782_ = lean_unbox(v_defValue_779_);
return v___x_782_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11___boxed(lean_object* v_opts_786_, lean_object* v_opt_787_){
_start:
{
uint8_t v_res_788_; lean_object* v_r_789_; 
v_res_788_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11(v_opts_786_, v_opt_787_);
lean_dec_ref(v_opt_787_);
lean_dec_ref(v_opts_786_);
v_r_789_ = lean_box(v_res_788_);
return v_r_789_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0(uint8_t v_suppressElabErrors_798_, lean_object* v_x_799_){
_start:
{
if (lean_obj_tag(v_x_799_) == 1)
{
lean_object* v_pre_800_; 
v_pre_800_ = lean_ctor_get(v_x_799_, 0);
switch(lean_obj_tag(v_pre_800_))
{
case 1:
{
lean_object* v_pre_801_; 
v_pre_801_ = lean_ctor_get(v_pre_800_, 0);
switch(lean_obj_tag(v_pre_801_))
{
case 0:
{
lean_object* v_str_802_; lean_object* v_str_803_; lean_object* v___x_804_; uint8_t v___x_805_; 
v_str_802_ = lean_ctor_get(v_x_799_, 1);
v_str_803_ = lean_ctor_get(v_pre_800_, 1);
v___x_804_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__0));
v___x_805_ = lean_string_dec_eq(v_str_803_, v___x_804_);
if (v___x_805_ == 0)
{
lean_object* v___x_806_; uint8_t v___x_807_; 
v___x_806_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__1));
v___x_807_ = lean_string_dec_eq(v_str_803_, v___x_806_);
if (v___x_807_ == 0)
{
return v___x_807_;
}
else
{
lean_object* v___x_808_; uint8_t v___x_809_; 
v___x_808_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__2));
v___x_809_ = lean_string_dec_eq(v_str_802_, v___x_808_);
if (v___x_809_ == 0)
{
return v___x_809_;
}
else
{
return v_suppressElabErrors_798_;
}
}
}
else
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__3));
v___x_811_ = lean_string_dec_eq(v_str_802_, v___x_810_);
if (v___x_811_ == 0)
{
return v___x_811_;
}
else
{
return v_suppressElabErrors_798_;
}
}
}
case 1:
{
lean_object* v_pre_812_; 
v_pre_812_ = lean_ctor_get(v_pre_801_, 0);
if (lean_obj_tag(v_pre_812_) == 0)
{
lean_object* v_str_813_; lean_object* v_str_814_; lean_object* v_str_815_; lean_object* v___x_816_; uint8_t v___x_817_; 
v_str_813_ = lean_ctor_get(v_x_799_, 1);
v_str_814_ = lean_ctor_get(v_pre_800_, 1);
v_str_815_ = lean_ctor_get(v_pre_801_, 1);
v___x_816_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__4));
v___x_817_ = lean_string_dec_eq(v_str_815_, v___x_816_);
if (v___x_817_ == 0)
{
return v___x_817_;
}
else
{
lean_object* v___x_818_; uint8_t v___x_819_; 
v___x_818_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__5));
v___x_819_ = lean_string_dec_eq(v_str_814_, v___x_818_);
if (v___x_819_ == 0)
{
return v___x_819_;
}
else
{
lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_820_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__6));
v___x_821_ = lean_string_dec_eq(v_str_813_, v___x_820_);
if (v___x_821_ == 0)
{
return v___x_821_;
}
else
{
return v_suppressElabErrors_798_;
}
}
}
}
else
{
uint8_t v___x_822_; 
v___x_822_ = 0;
return v___x_822_;
}
}
default: 
{
uint8_t v___x_823_; 
v___x_823_ = 0;
return v___x_823_;
}
}
}
case 0:
{
lean_object* v_str_824_; lean_object* v___x_825_; uint8_t v___x_826_; 
v_str_824_ = lean_ctor_get(v_x_799_, 1);
v___x_825_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___closed__7));
v___x_826_ = lean_string_dec_eq(v_str_824_, v___x_825_);
if (v___x_826_ == 0)
{
return v___x_826_;
}
else
{
return v_suppressElabErrors_798_;
}
}
default: 
{
uint8_t v___x_827_; 
v___x_827_ = 0;
return v___x_827_;
}
}
}
else
{
uint8_t v___x_828_; 
v___x_828_ = 0;
return v___x_828_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_829_, lean_object* v_x_830_){
_start:
{
uint8_t v_suppressElabErrors_boxed_831_; uint8_t v_res_832_; lean_object* v_r_833_; 
v_suppressElabErrors_boxed_831_ = lean_unbox(v_suppressElabErrors_829_);
v_res_832_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0(v_suppressElabErrors_boxed_831_, v_x_830_);
lean_dec(v_x_830_);
v_r_833_ = lean_box(v_res_832_);
return v_r_833_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6(lean_object* v_ref_835_, lean_object* v_msgData_836_, uint8_t v_severity_837_, uint8_t v_isSilent_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_){
_start:
{
lean_object* v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; uint8_t v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; uint8_t v___y_851_; lean_object* v_toCold_852_; lean_object* v___y_853_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; uint8_t v___y_886_; uint8_t v___y_887_; uint8_t v___y_888_; lean_object* v___y_889_; lean_object* v___y_903_; lean_object* v___y_904_; uint8_t v___y_905_; lean_object* v___y_906_; uint8_t v___y_907_; uint8_t v___y_908_; lean_object* v___y_909_; uint8_t v___y_913_; uint8_t v___y_914_; uint8_t v___x_924_; uint8_t v___y_926_; uint8_t v___x_932_; 
v___x_924_ = 2;
v___x_932_ = l_Lean_instBEqMessageSeverity_beq(v_severity_837_, v___x_924_);
if (v___x_932_ == 0)
{
v___y_926_ = v___x_932_;
goto v___jp_925_;
}
else
{
uint8_t v___x_933_; 
lean_inc_ref(v_msgData_836_);
v___x_933_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_836_);
if (v___x_933_ == 0)
{
v___y_926_ = v___x_933_;
goto v___jp_925_;
}
else
{
lean_object* v___x_934_; uint8_t v_tag_935_; 
lean_dec_ref(v_msgData_836_);
v___x_934_ = lean_box(0);
v_tag_935_ = 0;
struct lean_results_1 _res = {v___x_934_, v_tag_935_};
return _res;
}
}
v___jp_844_:
{
lean_object* v_currNamespace_854_; lean_object* v_openDecls_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v_env_860_; lean_object* v_nextMacroScope_861_; lean_object* v_ngen_862_; lean_object* v_auxDeclNGen_863_; lean_object* v_traceState_864_; lean_object* v_cache_865_; lean_object* v_recordedDeps_866_; lean_object* v_messages_867_; lean_object* v_infoState_868_; lean_object* v_snapshotTasks_869_; lean_object* v___x_871_; uint8_t v_isShared_872_; uint8_t v_isSharedCheck_880_; 
v_currNamespace_854_ = lean_ctor_get(v_toCold_852_, 4);
v_openDecls_855_ = lean_ctor_get(v_toCold_852_, 5);
lean_inc(v_openDecls_855_);
lean_inc(v_currNamespace_854_);
v___x_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_856_, 0, v_currNamespace_854_);
lean_ctor_set(v___x_856_, 1, v_openDecls_855_);
v___x_857_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_857_, 0, v___x_856_);
lean_ctor_set(v___x_857_, 1, v___y_847_);
lean_inc_ref(v___y_850_);
lean_inc_ref(v___y_849_);
v___x_858_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_858_, 0, v___y_849_);
lean_ctor_set(v___x_858_, 1, v___y_846_);
lean_ctor_set(v___x_858_, 2, v___y_845_);
lean_ctor_set(v___x_858_, 3, v___y_850_);
lean_ctor_set(v___x_858_, 4, v___x_857_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*5, v___y_851_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*5 + 1, v___y_848_);
lean_ctor_set_uint8(v___x_858_, sizeof(void*)*5 + 2, v_isSilent_838_);
v___x_859_ = lean_st_ref_take(v___y_853_);
v_env_860_ = lean_ctor_get(v___x_859_, 0);
v_nextMacroScope_861_ = lean_ctor_get(v___x_859_, 1);
v_ngen_862_ = lean_ctor_get(v___x_859_, 2);
v_auxDeclNGen_863_ = lean_ctor_get(v___x_859_, 3);
v_traceState_864_ = lean_ctor_get(v___x_859_, 4);
v_cache_865_ = lean_ctor_get(v___x_859_, 5);
v_recordedDeps_866_ = lean_ctor_get(v___x_859_, 6);
v_messages_867_ = lean_ctor_get(v___x_859_, 7);
v_infoState_868_ = lean_ctor_get(v___x_859_, 8);
v_snapshotTasks_869_ = lean_ctor_get(v___x_859_, 9);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_859_);
if (v_isSharedCheck_880_ == 0)
{
v___x_871_ = v___x_859_;
v_isShared_872_ = v_isSharedCheck_880_;
goto v_resetjp_870_;
}
else
{
lean_inc(v_snapshotTasks_869_);
lean_inc(v_infoState_868_);
lean_inc(v_messages_867_);
lean_inc(v_recordedDeps_866_);
lean_inc(v_cache_865_);
lean_inc(v_traceState_864_);
lean_inc(v_auxDeclNGen_863_);
lean_inc(v_ngen_862_);
lean_inc(v_nextMacroScope_861_);
lean_inc(v_env_860_);
lean_dec(v___x_859_);
v___x_871_ = lean_box(0);
v_isShared_872_ = v_isSharedCheck_880_;
goto v_resetjp_870_;
}
v_resetjp_870_:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_876_; 
v___x_873_ = lean_box(0);
v___x_874_ = l_Lean_MessageLog_add(v___x_858_, v_messages_867_);
if (v_isShared_872_ == 0)
{
lean_ctor_set(v___x_871_, 7, v___x_874_);
v___x_876_ = v___x_871_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_env_860_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_nextMacroScope_861_);
lean_ctor_set(v_reuseFailAlloc_879_, 2, v_ngen_862_);
lean_ctor_set(v_reuseFailAlloc_879_, 3, v_auxDeclNGen_863_);
lean_ctor_set(v_reuseFailAlloc_879_, 4, v_traceState_864_);
lean_ctor_set(v_reuseFailAlloc_879_, 5, v_cache_865_);
lean_ctor_set(v_reuseFailAlloc_879_, 6, v_recordedDeps_866_);
lean_ctor_set(v_reuseFailAlloc_879_, 7, v___x_874_);
lean_ctor_set(v_reuseFailAlloc_879_, 8, v_infoState_868_);
lean_ctor_set(v_reuseFailAlloc_879_, 9, v_snapshotTasks_869_);
v___x_876_ = v_reuseFailAlloc_879_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
lean_object* v___x_877_; uint8_t v_tag_878_; 
v___x_877_ = lean_st_ref_put(v___y_853_, v___x_876_);
v_tag_878_ = 0;
struct lean_results_1 _res = {v___x_873_, v_tag_878_};
return _res;
}
}
}
v___jp_881_:
{
lean_object* v_fileName_890_; lean_object* v_fileMap_891_; lean_object* v___x_892_; lean_object* v___y_893_; uint8_t v___y_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v_fileName_890_ = lean_ctor_get(v___y_884_, 0);
v_fileMap_891_ = lean_ctor_get(v___y_884_, 1);
v___x_892_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_836_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6_spec__9(v___x_892_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_891_, 2);
v___x_895_ = l_Lean_FileMap_toPosition(v_fileMap_891_, v___y_885_);
lean_dec(v___y_885_);
v___x_896_ = l_Lean_FileMap_toPosition(v_fileMap_891_, v___y_889_);
lean_dec(v___y_889_);
v___x_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
v___x_898_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0));
if (v___y_886_ == 0)
{
lean_dec_ref(v___y_882_);
v___y_845_ = v___x_897_;
v___y_846_ = v___x_895_;
v___y_847_ = v___y_893_;
v___y_848_ = v___y_887_;
v___y_849_ = v_fileName_890_;
v___y_850_ = v___x_898_;
v___y_851_ = v___y_888_;
v_toCold_852_ = v___y_883_;
v___y_853_ = v___y_842_;
goto v___jp_844_;
}
else
{
uint8_t v___x_899_; 
lean_inc(v___y_893_);
v___x_899_ = l_Lean_MessageData_hasTag(v___y_882_, v___y_893_);
if (v___x_899_ == 0)
{
lean_object* v___x_900_; uint8_t v_tag_901_; 
lean_dec_ref_known(v___x_897_, 1);
lean_dec_ref(v___x_895_);
lean_dec(v___y_893_);
v___x_900_ = lean_box(0);
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
else
{
v___y_845_ = v___x_897_;
v___y_846_ = v___x_895_;
v___y_847_ = v___y_893_;
v___y_848_ = v___y_887_;
v___y_849_ = v_fileName_890_;
v___y_850_ = v___x_898_;
v___y_851_ = v___y_888_;
v_toCold_852_ = v___y_883_;
v___y_853_ = v___y_842_;
goto v___jp_844_;
}
}
}
v___jp_902_:
{
lean_object* v___x_910_; 
v___x_910_ = l_Lean_Syntax_getTailPos_x3f(v___y_906_, v___y_908_);
lean_dec(v___y_906_);
if (!lean_is_scalar(v___x_910_))
{
lean_object* v_val_911_; 
v_val_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_val_911_);
lean_dec_ref_known(v___x_910_, 1);
v___y_882_ = v___y_903_;
v___y_883_ = v___y_904_;
v___y_884_ = v___y_904_;
v___y_885_ = v___y_909_;
v___y_886_ = v___y_905_;
v___y_887_ = v___y_907_;
v___y_888_ = v___y_908_;
v___y_889_ = v_val_911_;
goto v___jp_881_;
}
else
{
lean_inc(v___y_909_);
v___y_882_ = v___y_903_;
v___y_883_ = v___y_904_;
v___y_884_ = v___y_904_;
v___y_885_ = v___y_909_;
v___y_886_ = v___y_905_;
v___y_887_ = v___y_907_;
v___y_888_ = v___y_908_;
v___y_889_ = v___y_909_;
goto v___jp_881_;
}
}
v___jp_912_:
{
lean_object* v_toCold_915_; lean_object* v_ref_916_; uint8_t v_suppressElabErrors_917_; lean_object* v___x_918_; lean_object* v___f_919_; lean_object* v_ref_920_; lean_object* v___x_921_; 
v_toCold_915_ = lean_ctor_get(v___y_841_, 0);
v_ref_916_ = lean_ctor_get(v___y_841_, 2);
v_suppressElabErrors_917_ = lean_ctor_get_uint8(v___y_841_, sizeof(void*)*3 + 2);
v___x_918_ = lean_box(v_suppressElabErrors_917_);
v___f_919_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_919_, 0, v___x_918_);
v_ref_920_ = l_Lean_replaceRef(v_ref_835_, v_ref_916_);
v___x_921_ = l_Lean_Syntax_getPos_x3f(v_ref_920_, v___y_913_);
if (!lean_is_scalar(v___x_921_))
{
lean_object* v_val_923_; 
v_val_923_ = lean_ctor_get(v___x_921_, 0);
lean_inc(v_val_923_);
lean_dec_ref_known(v___x_921_, 1);
v___y_903_ = v___f_919_;
v___y_904_ = v_toCold_915_;
v___y_905_ = v_suppressElabErrors_917_;
v___y_906_ = v_ref_920_;
v___y_907_ = v___y_914_;
v___y_908_ = v___y_913_;
v___y_909_ = v_val_923_;
goto v___jp_902_;
}
else
{
lean_object* v___x_922_; 
v___x_922_ = lean_unsigned_to_nat(0u);
v___y_903_ = v___f_919_;
v___y_904_ = v_toCold_915_;
v___y_905_ = v_suppressElabErrors_917_;
v___y_906_ = v_ref_920_;
v___y_907_ = v___y_914_;
v___y_908_ = v___y_913_;
v___y_909_ = v___x_922_;
goto v___jp_902_;
}
}
v___jp_925_:
{
uint8_t v___x_927_; uint8_t v___x_928_; 
v___x_927_ = 1;
v___x_928_ = l_Lean_instBEqMessageSeverity_beq(v_severity_837_, v___x_927_);
if (v___x_928_ == 0)
{
v___y_913_ = v___y_926_;
v___y_914_ = v_severity_837_;
goto v___jp_912_;
}
else
{
lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_929_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_841_);
v___x_930_ = l_Lean_warningAsError;
v___x_931_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6_spec__11(v___x_929_, v___x_930_);
lean_dec_ref(v___x_929_);
if (v___x_931_ == 0)
{
v___y_913_ = v___y_926_;
v___y_914_ = v_severity_837_;
goto v___jp_912_;
}
else
{
v___y_913_ = v___y_926_;
v___y_914_ = v___x_924_;
goto v___jp_912_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___boxed(lean_object* v_ref_936_, lean_object* v_msgData_937_, lean_object* v_severity_938_, lean_object* v_isSilent_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
uint8_t v_severity_boxed_945_; uint8_t v_isSilent_boxed_946_; lean_object* v_res_947_; 
v_severity_boxed_945_ = lean_unbox(v_severity_938_);
v_isSilent_boxed_946_ = lean_unbox(v_isSilent_939_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6(v_ref_936_, v_msgData_937_, v_severity_boxed_945_, v_isSilent_boxed_946_, v___y_940_, v___y_941_, v___y_942_, v___y_943_);
v_res_947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_947_, 0, _res.v0);
}
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v_ref_936_);
return v_res_947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4(lean_object* v_msgData_948_, uint8_t v_severity_949_, uint8_t v_isSilent_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_){
_start:
{
lean_object* v_ref_956_; 
v_ref_956_ = lean_ctor_get(v___y_953_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6(v_ref_956_, v_msgData_948_, v_severity_949_, v_isSilent_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4___boxed(lean_object* v_msgData_959_, lean_object* v_severity_960_, lean_object* v_isSilent_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
uint8_t v_severity_boxed_967_; uint8_t v_isSilent_boxed_968_; lean_object* v_res_969_; 
v_severity_boxed_967_ = lean_unbox(v_severity_960_);
v_isSilent_boxed_968_ = lean_unbox(v_isSilent_961_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4(v_msgData_959_, v_severity_boxed_967_, v_isSilent_boxed_968_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3(lean_object* v_msgData_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
uint8_t v___x_976_; uint8_t v___x_977_; 
v___x_976_ = 1;
v___x_977_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4(v_msgData_970_, v___x_976_, v___x_977_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3___boxed(lean_object* v_msgData_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_){
_start:
{
lean_object* v_res_986_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3(v_msgData_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
return v_res_986_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_988_; lean_object* v___x_989_; 
v___x_988_ = lean_box(1);
v___x_989_ = lean_thunk_pure(v___x_988_);
return v___x_989_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; 
v___x_990_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_991_ = lean_box(0);
v___x_992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_992_, 0, v___x_991_);
lean_ctor_set(v___x_992_, 1, v___x_990_);
return v___x_992_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_994_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_993_);
return v___x_994_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_997_ = l_Lean_stringToMessageData(v___x_996_);
return v___x_997_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_999_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1000_ = l_Lean_stringToMessageData(v___x_999_);
return v___x_1000_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
v___x_1004_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__10_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1005_ = l_Lean_stringToMessageData(v___x_1004_);
return v___x_1005_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(uint8_t v_builtin_1006_, lean_object* v_decl_1007_, uint8_t v___x_1008_, lean_object* v___x_1009_, lean_object* v___x_1010_, lean_object* v_stx_1011_, uint8_t v_kind_1012_, lean_object* v_name_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1056_; lean_object* v___y_1057_; lean_object* v___y_1058_; lean_object* v___y_1059_; lean_object* v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
{
struct lean_results_1 _res = l_Lean_Attribute_Builtin_ensureNoArgs(v_stx_1011_, v___y_1016_, v___y_1017_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
uint8_t v___x_1126_; uint8_t v___x_1127_; 
lean_dec(v___y_1124_);
v___x_1126_ = 0;
v___x_1127_ = l_Lean_instBEqAttributeKind_beq(v_kind_1012_, v___x_1126_);
if (v___x_1127_ == 0)
{
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
return l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg(v_name_1013_, v_kind_1012_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
}
else
{
lean_dec(v_name_1013_);
goto v___jp_1099_;
}
}
else
{
lean_dec(v_name_1013_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
struct lean_results_1 _res = {v___y_1124_, v___y_1125_};
return _res;
}
v___jp_1019_:
{
lean_object* v___x_1027_; 
v___x_1027_ = lean_st_ref_get(v___y_1026_);
if (v_builtin_1006_ == 0)
{
lean_object* v_env_1028_; uint64_t v_javascriptHash_1029_; lean_object* v___x_1030_; lean_object* v_toEnvExtension_1031_; lean_object* v_addEntryFn_1032_; lean_object* v_asyncMode_1033_; uint8_t v_logWrites_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___f_1038_; lean_object* v___x_1039_; 
lean_dec(v___y_1021_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
v_env_1028_ = lean_ctor_get(v___x_1027_, 0);
lean_inc_ref(v_env_1028_);
lean_dec(v___x_1027_);
v_javascriptHash_1029_ = lean_ctor_get_uint64(v___y_1022_, sizeof(void*)*1);
lean_dec_ref(v___y_1022_);
v___x_1030_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
v_toEnvExtension_1031_ = lean_ctor_get(v___x_1030_, 0);
v_addEntryFn_1032_ = lean_ctor_get(v___x_1030_, 3);
v_asyncMode_1033_ = lean_ctor_get(v_toEnvExtension_1031_, 2);
v_logWrites_1034_ = lean_ctor_get_uint8(v_toEnvExtension_1031_, sizeof(void*)*6);
v___x_1035_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1035_, 0, v_decl_1007_);
lean_ctor_set(v___x_1035_, 1, v___y_1020_);
v___x_1036_ = lean_box_uint64(v_javascriptHash_1029_);
v___x_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set(v___x_1037_, 1, v___x_1035_);
lean_inc(v_addEntryFn_1032_);
v___f_1038_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_), 3, 2);
lean_closure_set(v___f_1038_, 0, v_addEntryFn_1032_);
lean_closure_set(v___f_1038_, 1, v___x_1037_);
v___x_1039_ = lean_box(0);
if (v_logWrites_1034_ == 0)
{
lean_object* v___x_1040_; 
lean_inc_ref(v_toEnvExtension_1031_);
v___x_1040_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1031_, v_env_1028_, v___f_1038_, v_asyncMode_1033_, v___x_1039_, v___x_1008_);
return l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(v___x_1040_, v___y_1024_, v___y_1026_);
}
else
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
lean_inc_ref_n(v_toEnvExtension_1031_, 2);
v___x_1043_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1031_, v_env_1028_);
lean_dec_ref(v_env_1028_);
v___x_1044_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1031_, v___x_1043_, v___f_1038_, v_asyncMode_1033_, v___x_1039_, v___x_1008_);
return l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(v___x_1044_, v___y_1024_, v___y_1026_);
}
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
lean_dec(v___x_1027_);
lean_dec_ref(v___y_1022_);
lean_dec_ref(v___y_1020_);
lean_inc(v___y_1021_);
lean_inc_n(v_decl_1007_, 2);
v___x_1047_ = l_Lean_mkConst(v_decl_1007_, v___y_1021_);
v___x_1048_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1049_ = l_Lean_Name_mkStr3(v___x_1009_, v___x_1010_, v___x_1048_);
v___x_1050_ = l_Lean_mkConst(v___x_1049_, v___y_1021_);
v___x_1051_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_decl_1007_);
v___x_1052_ = l_Lean_mkAppB(v___x_1050_, v___x_1051_, v___x_1047_);
return l_Lean_declareBuiltin(v_decl_1007_, v___x_1052_, v___y_1025_, v___y_1026_);
}
}
v___jp_1055_:
{
lean_object* v___x_1064_; lean_object* v_toEnvExtension_1065_; lean_object* v_asyncMode_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v_state_1071_; lean_object* v_snd_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1097_; 
v___x_1064_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
v_toEnvExtension_1065_ = lean_ctor_get(v___x_1064_, 0);
v_asyncMode_1066_ = lean_ctor_get(v_toEnvExtension_1065_, 2);
v___x_1067_ = lean_box(0);
v___x_1068_ = 0;
v___x_1069_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1070_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1069_, v_toEnvExtension_1065_, v___y_1059_, v_asyncMode_1066_, v___x_1067_, v___x_1068_);
lean_dec_ref(v___y_1059_);
v_state_1071_ = lean_ctor_get(v___x_1070_, 1);
lean_inc(v_state_1071_);
lean_dec(v___x_1070_);
v_snd_1072_ = lean_ctor_get(v_state_1071_, 1);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_state_1071_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v_state_1071_, 0);
lean_dec(v_unused_1098_);
v___x_1074_ = v_state_1071_;
v_isShared_1075_ = v_isSharedCheck_1097_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_snd_1072_);
lean_dec(v_state_1071_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1097_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
uint64_t v_javascriptHash_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v_javascriptHash_1076_ = lean_ctor_get_uint64(v___y_1058_, sizeof(void*)*1);
v___x_1077_ = lean_thunk_get_own(v_snd_1072_);
lean_dec(v_snd_1072_);
v___x_1078_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_1077_, v_javascriptHash_1076_);
lean_dec(v___x_1077_);
if (lean_obj_tag(v___x_1078_) == 1)
{
lean_object* v_val_1079_; lean_object* v_fst_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1095_; 
v_val_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc(v_val_1079_);
lean_dec_ref_known(v___x_1078_, 1);
v_fst_1080_ = lean_ctor_get(v_val_1079_, 0);
v_isSharedCheck_1095_ = !lean_is_exclusive(v_val_1079_);
if (v_isSharedCheck_1095_ == 0)
{
lean_object* v_unused_1096_; 
v_unused_1096_ = lean_ctor_get(v_val_1079_, 1);
lean_dec(v_unused_1096_);
v___x_1082_ = v_val_1079_;
v_isShared_1083_ = v_isSharedCheck_1095_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_fst_1080_);
lean_dec(v_val_1079_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1095_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1087_; 
v___x_1084_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1085_ = l_Lean_MessageData_ofConstName(v_fst_1080_, v___x_1008_);
if (v_isShared_1083_ == 0)
{
lean_ctor_set_tag(v___x_1082_, 8);
lean_ctor_set(v___x_1082_, 1, v___x_1085_);
lean_ctor_set(v___x_1082_, 0, v___x_1084_);
v___x_1087_ = v___x_1082_;
goto v_reusejp_1086_;
}
else
{
lean_object* v_reuseFailAlloc_1094_; 
v_reuseFailAlloc_1094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1094_, 0, v___x_1084_);
lean_ctor_set(v_reuseFailAlloc_1094_, 1, v___x_1085_);
v___x_1087_ = v_reuseFailAlloc_1094_;
goto v_reusejp_1086_;
}
v_reusejp_1086_:
{
lean_object* v___x_1088_; lean_object* v___x_1090_; 
v___x_1088_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set_tag(v___x_1074_, 8);
lean_ctor_set(v___x_1074_, 1, v___x_1088_);
lean_ctor_set(v___x_1074_, 0, v___x_1087_);
v___x_1090_ = v___x_1074_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v___x_1087_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
lean_object* v___y_1091_; uint8_t v___y_1092_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3(v___x_1090_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v___y_1091_ = _res.v0;
v___y_1092_ = _res.v1;
}
if (v___y_1092_ == 0)
{
lean_dec(v___y_1091_);
v___y_1020_ = v___y_1056_;
v___y_1021_ = v___y_1057_;
v___y_1022_ = v___y_1058_;
v___y_1023_ = v___y_1060_;
v___y_1024_ = v___y_1061_;
v___y_1025_ = v___y_1062_;
v___y_1026_ = v___y_1063_;
goto v___jp_1019_;
}
else
{
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
struct lean_results_1 _res = {v___y_1091_, v___y_1092_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___x_1078_);
lean_del_object(v___x_1074_);
v___y_1020_ = v___y_1056_;
v___y_1021_ = v___y_1057_;
v___y_1022_ = v___y_1058_;
v___y_1023_ = v___y_1060_;
v___y_1024_ = v___y_1061_;
v___y_1025_ = v___y_1062_;
v___y_1026_ = v___y_1063_;
goto v___jp_1019_;
}
}
}
v___jp_1099_:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___y_1108_; uint8_t v___y_1109_; 
v___x_1100_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__8_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1101_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__9_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
lean_inc_ref(v___x_1010_);
lean_inc_ref(v___x_1009_);
v___x_1102_ = l_Lean_Name_mkStr4(v___x_1009_, v___x_1010_, v___x_1100_, v___x_1101_);
v___x_1103_ = lean_box(0);
lean_inc(v_decl_1007_);
v___x_1104_ = l_Lean_Expr_const___override(v_decl_1007_, v___x_1103_);
v___x_1105_ = lean_unsigned_to_nat(1u);
v___x_1106_ = lean_mk_empty_array_with_capacity(v___x_1105_);
v___x_1107_ = lean_array_push(v___x_1106_, v___x_1104_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_1102_, v___x_1107_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
lean_object* v___y_1110_; uint8_t v___y_1111_; 
lean_inc(v___y_1108_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(v___y_1108_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
lean_object* v___x_1112_; 
v___x_1112_ = lean_st_ref_get(v___y_1017_);
if (v_builtin_1006_ == 0)
{
lean_object* v_env_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; uint64_t v_javascriptHash_1116_; lean_object* v___x_1117_; 
v_env_1113_ = lean_ctor_get(v___x_1112_, 0);
lean_inc_ref(v_env_1113_);
lean_dec(v___x_1112_);
v___x_1114_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef;
v___x_1115_ = lean_st_ref_get(v___x_1114_);
v_javascriptHash_1116_ = lean_ctor_get_uint64(v___y_1110_, sizeof(void*)*1);
v___x_1117_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_1115_, v_javascriptHash_1116_);
lean_dec(v___x_1115_);
if (lean_obj_tag(v___x_1117_) == 1)
{
lean_object* v___x_1118_; lean_object* v___y_1119_; uint8_t v___y_1120_; 
lean_dec_ref_known(v___x_1117_, 1);
v___x_1118_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__11_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3(v___x_1118_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
lean_dec(v___y_1119_);
v___y_1056_ = v___y_1108_;
v___y_1057_ = v___x_1103_;
v___y_1058_ = v___y_1110_;
v___y_1059_ = v_env_1113_;
v___y_1060_ = v___y_1014_;
v___y_1061_ = v___y_1015_;
v___y_1062_ = v___y_1016_;
v___y_1063_ = v___y_1017_;
goto v___jp_1055_;
}
else
{
lean_dec_ref(v_env_1113_);
lean_dec(v___y_1110_);
lean_dec(v___y_1108_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
struct lean_results_1 _res = {v___y_1119_, v___y_1120_};
return _res;
}
}
else
{
lean_dec(v___x_1117_);
v___y_1056_ = v___y_1108_;
v___y_1057_ = v___x_1103_;
v___y_1058_ = v___y_1110_;
v___y_1059_ = v_env_1113_;
v___y_1060_ = v___y_1014_;
v___y_1061_ = v___y_1015_;
v___y_1062_ = v___y_1016_;
v___y_1063_ = v___y_1017_;
goto v___jp_1055_;
}
}
else
{
lean_object* v_env_1121_; 
v_env_1121_ = lean_ctor_get(v___x_1112_, 0);
lean_inc_ref(v_env_1121_);
lean_dec(v___x_1112_);
v___y_1056_ = v___y_1108_;
v___y_1057_ = v___x_1103_;
v___y_1058_ = v___y_1110_;
v___y_1059_ = v_env_1121_;
v___y_1060_ = v___y_1014_;
v___y_1061_ = v___y_1015_;
v___y_1062_ = v___y_1016_;
v___y_1063_ = v___y_1017_;
goto v___jp_1055_;
}
}
else
{
uint8_t v_tag_1122_; 
lean_dec(v___y_1108_);
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
v_tag_1122_ = 1;
struct lean_results_1 _res = {v___y_1110_, v_tag_1122_};
return _res;
}
}
else
{
uint8_t v_tag_1123_; 
lean_dec_ref(v___x_1010_);
lean_dec_ref(v___x_1009_);
lean_dec(v_decl_1007_);
v_tag_1123_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1123_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v_builtin_1130_, lean_object* v_decl_1131_, lean_object* v___x_1132_, lean_object* v___x_1133_, lean_object* v___x_1134_, lean_object* v_stx_1135_, lean_object* v_kind_1136_, lean_object* v_name_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_){
_start:
{
uint8_t v_builtin_boxed_1143_; uint8_t v___x_10870__boxed_1144_; uint8_t v_kind_boxed_1145_; lean_object* v_res_1146_; 
v_builtin_boxed_1143_ = lean_unbox(v_builtin_1130_);
v___x_10870__boxed_1144_ = lean_unbox(v___x_1132_);
v_kind_boxed_1145_ = lean_unbox(v_kind_1136_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v_builtin_boxed_1143_, v_decl_1131_, v___x_10870__boxed_1144_, v___x_1133_, v___x_1134_, v_stx_1135_, v_kind_boxed_1145_, v_name_1137_, v___y_1138_, v___y_1139_, v___y_1140_, v___y_1141_);
v_res_1146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1146_, 0, _res.v0);
}
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
lean_dec(v___y_1139_);
lean_dec_ref(v___y_1138_);
return v_res_1146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0(lean_object* v___y_1147_, uint8_t v_isExporting_1148_, lean_object* v___x_1149_, lean_object* v___y_1150_, lean_object* v___x_1151_, lean_object* v_a_x3f_1152_){
_start:
{
lean_object* v___x_1154_; lean_object* v_env_1155_; lean_object* v_nextMacroScope_1156_; lean_object* v_ngen_1157_; lean_object* v_auxDeclNGen_1158_; lean_object* v_traceState_1159_; lean_object* v_recordedDeps_1160_; lean_object* v_messages_1161_; lean_object* v_infoState_1162_; lean_object* v_snapshotTasks_1163_; lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1188_; 
v___x_1154_ = lean_st_ref_take(v___y_1147_);
v_env_1155_ = lean_ctor_get(v___x_1154_, 0);
v_nextMacroScope_1156_ = lean_ctor_get(v___x_1154_, 1);
v_ngen_1157_ = lean_ctor_get(v___x_1154_, 2);
v_auxDeclNGen_1158_ = lean_ctor_get(v___x_1154_, 3);
v_traceState_1159_ = lean_ctor_get(v___x_1154_, 4);
v_recordedDeps_1160_ = lean_ctor_get(v___x_1154_, 6);
v_messages_1161_ = lean_ctor_get(v___x_1154_, 7);
v_infoState_1162_ = lean_ctor_get(v___x_1154_, 8);
v_snapshotTasks_1163_ = lean_ctor_get(v___x_1154_, 9);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___x_1154_);
if (v_isSharedCheck_1188_ == 0)
{
lean_object* v_unused_1189_; 
v_unused_1189_ = lean_ctor_get(v___x_1154_, 5);
lean_dec(v_unused_1189_);
v___x_1165_ = v___x_1154_;
v_isShared_1166_ = v_isSharedCheck_1188_;
goto v_resetjp_1164_;
}
else
{
lean_inc(v_snapshotTasks_1163_);
lean_inc(v_infoState_1162_);
lean_inc(v_messages_1161_);
lean_inc(v_recordedDeps_1160_);
lean_inc(v_traceState_1159_);
lean_inc(v_auxDeclNGen_1158_);
lean_inc(v_ngen_1157_);
lean_inc(v_nextMacroScope_1156_);
lean_inc(v_env_1155_);
lean_dec(v___x_1154_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1188_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1167_ = l_Lean_Environment_setExporting(v_env_1155_, v_isExporting_1148_);
if (v_isShared_1166_ == 0)
{
lean_ctor_set(v___x_1165_, 5, v___x_1149_);
lean_ctor_set(v___x_1165_, 0, v___x_1167_);
v___x_1169_ = v___x_1165_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1167_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_nextMacroScope_1156_);
lean_ctor_set(v_reuseFailAlloc_1187_, 2, v_ngen_1157_);
lean_ctor_set(v_reuseFailAlloc_1187_, 3, v_auxDeclNGen_1158_);
lean_ctor_set(v_reuseFailAlloc_1187_, 4, v_traceState_1159_);
lean_ctor_set(v_reuseFailAlloc_1187_, 5, v___x_1149_);
lean_ctor_set(v_reuseFailAlloc_1187_, 6, v_recordedDeps_1160_);
lean_ctor_set(v_reuseFailAlloc_1187_, 7, v_messages_1161_);
lean_ctor_set(v_reuseFailAlloc_1187_, 8, v_infoState_1162_);
lean_ctor_set(v_reuseFailAlloc_1187_, 9, v_snapshotTasks_1163_);
v___x_1169_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v_mctx_1172_; lean_object* v_zetaDeltaFVarIds_1173_; lean_object* v_postponed_1174_; lean_object* v_diag_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1185_; 
v___x_1170_ = lean_st_ref_put(v___y_1147_, v___x_1169_);
v___x_1171_ = lean_st_ref_take(v___y_1150_);
v_mctx_1172_ = lean_ctor_get(v___x_1171_, 0);
v_zetaDeltaFVarIds_1173_ = lean_ctor_get(v___x_1171_, 2);
v_postponed_1174_ = lean_ctor_get(v___x_1171_, 3);
v_diag_1175_ = lean_ctor_get(v___x_1171_, 4);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1171_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v___x_1171_, 1);
lean_dec(v_unused_1186_);
v___x_1177_ = v___x_1171_;
v_isShared_1178_ = v_isSharedCheck_1185_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_diag_1175_);
lean_inc(v_postponed_1174_);
lean_inc(v_zetaDeltaFVarIds_1173_);
lean_inc(v_mctx_1172_);
lean_dec(v___x_1171_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1185_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
lean_object* v___x_1179_; lean_object* v___x_1181_; 
v___x_1179_ = lean_box(0);
if (v_isShared_1178_ == 0)
{
lean_ctor_set(v___x_1177_, 1, v___x_1151_);
v___x_1181_ = v___x_1177_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v_mctx_1172_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1184_, 2, v_zetaDeltaFVarIds_1173_);
lean_ctor_set(v_reuseFailAlloc_1184_, 3, v_postponed_1174_);
lean_ctor_set(v_reuseFailAlloc_1184_, 4, v_diag_1175_);
v___x_1181_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v___x_1182_; uint8_t v_tag_1183_; 
v___x_1182_ = lean_st_ref_put(v___y_1150_, v___x_1181_);
v_tag_1183_ = 0;
struct lean_results_1 _res = {v___x_1179_, v_tag_1183_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0___boxed(lean_object* v___y_1190_, lean_object* v_isExporting_1191_, lean_object* v___x_1192_, lean_object* v___y_1193_, lean_object* v___x_1194_, lean_object* v_a_x3f_1195_, lean_object* v___y_1196_){
_start:
{
uint8_t v_isExporting_boxed_1197_; lean_object* v_res_1198_; 
v_isExporting_boxed_1197_ = lean_unbox(v_isExporting_1191_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0(v___y_1190_, v_isExporting_boxed_1197_, v___x_1192_, v___y_1193_, v___x_1194_, v_a_x3f_1195_);
v_res_1198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1198_, 0, _res.v0);
}
lean_dec(v_a_x3f_1195_);
lean_dec(v___y_1193_);
lean_dec(v___y_1190_);
return v_res_1198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg(lean_object* v_x_1199_, uint8_t v_isExporting_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
lean_object* v___x_1206_; lean_object* v_env_1207_; lean_object* v___x_1208_; uint8_t v_isModule_1209_; 
v___x_1206_ = lean_st_ref_get(v___y_1204_);
v_env_1207_ = lean_ctor_get(v___x_1206_, 0);
lean_inc_ref(v_env_1207_);
lean_dec(v___x_1206_);
v___x_1208_ = l_Lean_Environment_header(v_env_1207_);
v_isModule_1209_ = lean_ctor_get_uint8(v___x_1208_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1208_);
if (v_isModule_1209_ == 0)
{
lean_object* v___x_1210_; 
lean_dec_ref(v_env_1207_);
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
v___x_1210_ = lean_apply_5(v_x_1199_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1210_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1210_);
lean_dec_ref(v___x_1210_);
return _res;
}
else
{
uint8_t v_isExporting_1211_; 
v_isExporting_1211_ = lean_ctor_get_uint8(v_env_1207_, sizeof(void*)*13);
lean_dec_ref(v_env_1207_);
if (v_isExporting_1200_ == 0)
{
if (v_isExporting_1211_ == 0)
{
lean_object* v___x_1266_; 
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
v___x_1266_ = lean_apply_5(v_x_1199_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1266_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1266_);
lean_dec_ref(v___x_1266_);
return _res;
}
else
{
goto v___jp_1212_;
}
}
else
{
if (v_isExporting_1211_ == 0)
{
goto v___jp_1212_;
}
else
{
lean_object* v___x_1267_; 
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
v___x_1267_ = lean_apply_5(v_x_1199_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1267_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1267_);
lean_dec_ref(v___x_1267_);
return _res;
}
}
v___jp_1212_:
{
lean_object* v___x_1213_; lean_object* v_env_1214_; lean_object* v_nextMacroScope_1215_; lean_object* v_ngen_1216_; lean_object* v_auxDeclNGen_1217_; lean_object* v_traceState_1218_; lean_object* v_recordedDeps_1219_; lean_object* v_messages_1220_; lean_object* v_infoState_1221_; lean_object* v_snapshotTasks_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1264_; 
v___x_1213_ = lean_st_ref_take(v___y_1204_);
v_env_1214_ = lean_ctor_get(v___x_1213_, 0);
v_nextMacroScope_1215_ = lean_ctor_get(v___x_1213_, 1);
v_ngen_1216_ = lean_ctor_get(v___x_1213_, 2);
v_auxDeclNGen_1217_ = lean_ctor_get(v___x_1213_, 3);
v_traceState_1218_ = lean_ctor_get(v___x_1213_, 4);
v_recordedDeps_1219_ = lean_ctor_get(v___x_1213_, 6);
v_messages_1220_ = lean_ctor_get(v___x_1213_, 7);
v_infoState_1221_ = lean_ctor_get(v___x_1213_, 8);
v_snapshotTasks_1222_ = lean_ctor_get(v___x_1213_, 9);
v_isSharedCheck_1264_ = !lean_is_exclusive(v___x_1213_);
if (v_isSharedCheck_1264_ == 0)
{
lean_object* v_unused_1265_; 
v_unused_1265_ = lean_ctor_get(v___x_1213_, 5);
lean_dec(v_unused_1265_);
v___x_1224_ = v___x_1213_;
v_isShared_1225_ = v_isSharedCheck_1264_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_snapshotTasks_1222_);
lean_inc(v_infoState_1221_);
lean_inc(v_messages_1220_);
lean_inc(v_recordedDeps_1219_);
lean_inc(v_traceState_1218_);
lean_inc(v_auxDeclNGen_1217_);
lean_inc(v_ngen_1216_);
lean_inc(v_nextMacroScope_1215_);
lean_inc(v_env_1214_);
lean_dec(v___x_1213_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1264_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1226_ = l_Lean_Environment_setExporting(v_env_1214_, v_isExporting_1200_);
v___x_1227_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__1);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 5, v___x_1227_);
lean_ctor_set(v___x_1224_, 0, v___x_1226_);
v___x_1229_ = v___x_1224_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v_nextMacroScope_1215_);
lean_ctor_set(v_reuseFailAlloc_1263_, 2, v_ngen_1216_);
lean_ctor_set(v_reuseFailAlloc_1263_, 3, v_auxDeclNGen_1217_);
lean_ctor_set(v_reuseFailAlloc_1263_, 4, v_traceState_1218_);
lean_ctor_set(v_reuseFailAlloc_1263_, 5, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1263_, 6, v_recordedDeps_1219_);
lean_ctor_set(v_reuseFailAlloc_1263_, 7, v_messages_1220_);
lean_ctor_set(v_reuseFailAlloc_1263_, 8, v_infoState_1221_);
lean_ctor_set(v_reuseFailAlloc_1263_, 9, v_snapshotTasks_1222_);
v___x_1229_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v_mctx_1232_; lean_object* v_zetaDeltaFVarIds_1233_; lean_object* v_postponed_1234_; lean_object* v_diag_1235_; lean_object* v___x_1237_; uint8_t v_isShared_1238_; uint8_t v_isSharedCheck_1261_; 
v___x_1230_ = lean_st_ref_put(v___y_1204_, v___x_1229_);
v___x_1231_ = lean_st_ref_take(v___y_1202_);
v_mctx_1232_ = lean_ctor_get(v___x_1231_, 0);
v_zetaDeltaFVarIds_1233_ = lean_ctor_get(v___x_1231_, 2);
v_postponed_1234_ = lean_ctor_get(v___x_1231_, 3);
v_diag_1235_ = lean_ctor_get(v___x_1231_, 4);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1231_);
if (v_isSharedCheck_1261_ == 0)
{
lean_object* v_unused_1262_; 
v_unused_1262_ = lean_ctor_get(v___x_1231_, 1);
lean_dec(v_unused_1262_);
v___x_1237_ = v___x_1231_;
v_isShared_1238_ = v_isSharedCheck_1261_;
goto v_resetjp_1236_;
}
else
{
lean_inc(v_diag_1235_);
lean_inc(v_postponed_1234_);
lean_inc(v_zetaDeltaFVarIds_1233_);
lean_inc(v_mctx_1232_);
lean_dec(v___x_1231_);
v___x_1237_ = lean_box(0);
v_isShared_1238_ = v_isSharedCheck_1261_;
goto v_resetjp_1236_;
}
v_resetjp_1236_:
{
lean_object* v___x_1239_; lean_object* v___x_1241_; 
v___x_1239_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__6);
if (v_isShared_1238_ == 0)
{
lean_ctor_set(v___x_1237_, 1, v___x_1239_);
v___x_1241_ = v___x_1237_;
goto v_reusejp_1240_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_mctx_1232_);
lean_ctor_set(v_reuseFailAlloc_1260_, 1, v___x_1239_);
lean_ctor_set(v_reuseFailAlloc_1260_, 2, v_zetaDeltaFVarIds_1233_);
lean_ctor_set(v_reuseFailAlloc_1260_, 3, v_postponed_1234_);
lean_ctor_set(v_reuseFailAlloc_1260_, 4, v_diag_1235_);
v___x_1241_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1240_;
}
v_reusejp_1240_:
{
lean_object* v___x_1242_; lean_object* v_r_1243_; 
v___x_1242_ = lean_st_ref_put(v___y_1202_, v___x_1241_);
lean_inc(v___y_1204_);
lean_inc_ref(v___y_1203_);
lean_inc(v___y_1202_);
lean_inc_ref(v___y_1201_);
v_r_1243_ = lean_apply_5(v_x_1199_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, lean_box(0));
if (lean_ptr_tag(v_r_1243_) == 0)
{
lean_object* v_a_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1254_; 
v_a_1244_ = lean_ctor_get(v_r_1243_, 0);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_r_1243_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1246_ = v_r_1243_;
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_a_1244_);
lean_dec(v_r_1243_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1249_; 
lean_inc(v_a_1244_);
if (v_isShared_1247_ == 0)
{
lean_ctor_set_tag(v___x_1246_, 1);
v___x_1249_ = v___x_1246_;
goto v_reusejp_1248_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_a_1244_);
v___x_1249_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1248_;
}
v_reusejp_1248_:
{
lean_object* v___y_1250_; uint8_t v___y_1251_; uint8_t v_tag_1252_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0(v___y_1204_, v_isExporting_1211_, v___x_1227_, v___y_1202_, v___x_1239_, v___x_1249_);
v___y_1250_ = _res.v0;
v___y_1251_ = _res.v1;
}
lean_dec_ref(v___x_1249_);
lean_dec(v___y_1250_);
v_tag_1252_ = 0;
struct lean_results_1 _res = {v_a_1244_, v_tag_1252_};
return _res;
}
}
}
else
{
lean_object* v_a_1255_; lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; uint8_t v_tag_1259_; 
v_a_1255_ = lean_ctor_get(v_r_1243_, 0);
lean_inc(v_a_1255_);
lean_dec_ref_known(v_r_1243_, 1);
v___x_1256_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___lam__0(v___y_1204_, v_isExporting_1211_, v___x_1227_, v___y_1202_, v___x_1239_, v___x_1256_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
lean_dec(v___y_1257_);
v_tag_1259_ = 1;
struct lean_results_1 _res = {v_a_1255_, v_tag_1259_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg___boxed(lean_object* v_x_1268_, lean_object* v_isExporting_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
uint8_t v_isExporting_boxed_1275_; lean_object* v_res_1276_; 
v_isExporting_boxed_1275_ = lean_unbox(v_isExporting_1269_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg(v_x_1268_, v_isExporting_boxed_1275_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg(lean_object* v_x_1277_, uint8_t v_when_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
if (v_when_1278_ == 0)
{
lean_object* v___x_1284_; 
lean_inc(v___y_1282_);
lean_inc_ref(v___y_1281_);
lean_inc(v___y_1280_);
lean_inc_ref(v___y_1279_);
v___x_1284_ = lean_apply_5(v_x_1277_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1284_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1284_);
lean_dec_ref(v___x_1284_);
return _res;
}
else
{
uint8_t v___x_1285_; 
v___x_1285_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg(v_x_1277_, v___x_1285_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg___boxed(lean_object* v_x_1288_, lean_object* v_when_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
uint8_t v_when_boxed_1295_; lean_object* v_res_1296_; 
v_when_boxed_1295_ = lean_unbox(v_when_1289_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg(v_x_1288_, v_when_boxed_1295_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
v_res_1296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1296_, 0, _res.v0);
}
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
return v_res_1296_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
v___x_1297_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___redArg___closed__0);
v___x_1298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1298_, 0, v___x_1297_);
return v___x_1298_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1299_ = lean_box(1);
v___x_1300_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_1301_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1302_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1301_);
lean_ctor_set(v___x_1302_, 1, v___x_1300_);
lean_ctor_set(v___x_1302_, 2, v___x_1299_);
return v___x_1302_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; 
v___x_1305_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
lean_ctor_set(v___x_1307_, 2, v___x_1306_);
lean_ctor_set(v___x_1307_, 3, v___x_1306_);
lean_ctor_set(v___x_1307_, 4, v___x_1305_);
lean_ctor_set(v___x_1307_, 5, v___x_1305_);
lean_ctor_set(v___x_1307_, 6, v___x_1305_);
lean_ctor_set(v___x_1307_, 7, v___x_1305_);
lean_ctor_set(v___x_1307_, 8, v___x_1305_);
lean_ctor_set(v___x_1307_, 9, v___x_1305_);
lean_ctor_set(v___x_1307_, 10, v___x_1305_);
return v___x_1307_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1308_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1309_, 0, v___x_1308_);
lean_ctor_set(v___x_1309_, 1, v___x_1308_);
return v___x_1309_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; 
v___x_1310_ = lean_unsigned_to_nat(0u);
v___x_1311_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1312_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1312_, 0, v___x_1311_);
lean_ctor_set(v___x_1312_, 1, v___x_1311_);
lean_ctor_set(v___x_1312_, 2, v___x_1310_);
return v___x_1312_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; 
v___x_1313_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__6___closed__0);
v___x_1314_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__5);
v___x_1315_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1316_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1317_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1318_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2);
v___x_1319_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1319_, 0, v___x_1318_);
lean_ctor_set(v___x_1319_, 1, v___x_1317_);
lean_ctor_set(v___x_1319_, 2, v___x_1316_);
lean_ctor_set(v___x_1319_, 3, v___x_1317_);
lean_ctor_set(v___x_1319_, 4, v___x_1317_);
lean_ctor_set(v___x_1319_, 5, v___x_1317_);
lean_ctor_set(v___x_1319_, 6, v___x_1315_);
lean_ctor_set(v___x_1319_, 7, v___x_1314_);
lean_ctor_set(v___x_1319_, 8, v___x_1313_);
return v___x_1319_;
}
}
static lean_object* _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1321_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1320_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
lean_ctor_set(v___x_1321_, 2, v___x_1320_);
lean_ctor_set(v___x_1321_, 3, v___x_1320_);
lean_ctor_set(v___x_1321_, 4, v___x_1320_);
return v___x_1321_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(uint8_t v_builtin_1322_, uint8_t v___x_1323_, lean_object* v___x_1324_, lean_object* v___x_1325_, lean_object* v_name_1326_, lean_object* v___x_1327_, lean_object* v_decl_1328_, lean_object* v_stx_1329_, uint8_t v_kind_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___f_1337_; uint8_t v___x_1338_; uint8_t v___x_1339_; uint8_t v___x_1340_; uint8_t v___x_1341_; lean_object* v___x_1342_; uint64_t v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; 
v___x_1334_ = lean_box(v_builtin_1322_);
v___x_1335_ = lean_box(v___x_1323_);
v___x_1336_ = lean_box(v_kind_1330_);
v___f_1337_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed), 13, 8);
lean_closure_set(v___f_1337_, 0, v___x_1334_);
lean_closure_set(v___f_1337_, 1, v_decl_1328_);
lean_closure_set(v___f_1337_, 2, v___x_1335_);
lean_closure_set(v___f_1337_, 3, v___x_1324_);
lean_closure_set(v___f_1337_, 4, v___x_1325_);
lean_closure_set(v___f_1337_, 5, v_stx_1329_);
lean_closure_set(v___f_1337_, 6, v___x_1336_);
lean_closure_set(v___f_1337_, 7, v_name_1326_);
v___x_1338_ = 0;
v___x_1339_ = 1;
v___x_1340_ = 0;
v___x_1341_ = 2;
v___x_1342_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v___x_1342_, 0, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 1, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 2, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 3, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 4, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 5, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 6, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 7, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 8, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 9, v___x_1339_);
lean_ctor_set_uint8(v___x_1342_, 10, v___x_1340_);
lean_ctor_set_uint8(v___x_1342_, 11, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 12, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 13, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 14, v___x_1341_);
lean_ctor_set_uint8(v___x_1342_, 15, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 16, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 17, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 18, v___x_1323_);
lean_ctor_set_uint8(v___x_1342_, 19, v___x_1338_);
lean_ctor_set_uint8(v___x_1342_, 20, v___x_1323_);
v___x_1343_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1342_);
v___x_1344_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1344_, 0, v___x_1342_);
lean_ctor_set_uint64(v___x_1344_, sizeof(void*)*1, v___x_1343_);
v___x_1345_ = lean_unsigned_to_nat(0u);
v___x_1346_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0_spec__0___closed__3);
v___x_1347_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1348_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1349_ = lean_box(0);
lean_inc(v___x_1327_);
v___x_1350_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1350_, 0, v___x_1344_);
lean_ctor_set(v___x_1350_, 1, v___x_1327_);
lean_ctor_set(v___x_1350_, 2, v___x_1347_);
lean_ctor_set(v___x_1350_, 3, v___x_1348_);
lean_ctor_set(v___x_1350_, 4, v___x_1349_);
lean_ctor_set(v___x_1350_, 5, v___x_1345_);
lean_ctor_set(v___x_1350_, 6, v___x_1349_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7, v___x_1338_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 1, v___x_1338_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 2, v___x_1338_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*7 + 3, v___x_1323_);
v___x_1351_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1352_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1353_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__7_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1354_, 0, v___x_1351_);
lean_ctor_set(v___x_1354_, 1, v___x_1352_);
lean_ctor_set(v___x_1354_, 2, v___x_1327_);
lean_ctor_set(v___x_1354_, 3, v___x_1346_);
lean_ctor_set(v___x_1354_, 4, v___x_1353_);
v___x_1355_ = lean_st_mk_ref(v___x_1354_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg(v___f_1337_, v___x_1323_, v___x_1350_, v___x_1355_, v___y_1331_, v___y_1332_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
lean_dec_ref_known(v___x_1350_, 7);
if (v___y_1357_ == 0)
{
lean_object* v___x_1358_; uint8_t v_tag_1359_; 
v___x_1358_ = lean_st_ref_get(v___x_1355_);
lean_dec(v___x_1355_);
lean_dec(v___x_1358_);
v_tag_1359_ = 0;
struct lean_results_1 _res = {v___y_1356_, v_tag_1359_};
return _res;
}
else
{
lean_dec(v___x_1355_);
struct lean_results_1 _res = {v___y_1356_, v___y_1357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v_builtin_1360_, lean_object* v___x_1361_, lean_object* v___x_1362_, lean_object* v___x_1363_, lean_object* v_name_1364_, lean_object* v___x_1365_, lean_object* v_decl_1366_, lean_object* v_stx_1367_, lean_object* v_kind_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_){
_start:
{
uint8_t v_builtin_boxed_1372_; uint8_t v___x_11448__boxed_1373_; uint8_t v_kind_boxed_1374_; lean_object* v_res_1375_; 
v_builtin_boxed_1372_ = lean_unbox(v_builtin_1360_);
v___x_11448__boxed_1373_ = lean_unbox(v___x_1361_);
v_kind_boxed_1374_ = lean_unbox(v_kind_1368_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v_builtin_boxed_1372_, v___x_11448__boxed_1373_, v___x_1362_, v___x_1363_, v_name_1364_, v___x_1365_, v_decl_1366_, v_stx_1367_, v_kind_boxed_1374_, v___y_1369_, v___y_1370_);
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(lean_object* v___x_1383_, lean_object* v___f_1384_, uint8_t v_builtin_1385_, lean_object* v_name_1386_){
_start:
{
lean_object* v___f_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1391_; uint8_t v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___f_1395_; lean_object* v___y_1397_; 
lean_inc_n(v_name_1386_, 2);
v___f_1388_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed), 5, 1);
lean_closure_set(v___f_1388_, 0, v_name_1386_);
v___x_1389_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__0));
v___x_1390_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe___closed__1));
v___x_1391_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1392_ = 1;
v___x_1393_ = lean_box(v_builtin_1385_);
v___x_1394_ = lean_box(v___x_1392_);
v___f_1395_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed), 12, 6);
lean_closure_set(v___f_1395_, 0, v___x_1393_);
lean_closure_set(v___f_1395_, 1, v___x_1394_);
lean_closure_set(v___f_1395_, 2, v___x_1389_);
lean_closure_set(v___f_1395_, 3, v___x_1390_);
lean_closure_set(v___f_1395_, 4, v_name_1386_);
lean_closure_set(v___f_1395_, 5, v___x_1383_);
if (v_builtin_1385_ == 0)
{
lean_object* v___x_1407_; 
v___x_1407_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__3_spec__4_spec__6___closed__0));
v___y_1397_ = v___x_1407_;
goto v___jp_1396_;
}
else
{
lean_object* v___x_1408_; 
v___x_1408_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___y_1397_ = v___x_1408_;
goto v___jp_1396_;
}
v___jp_1396_:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v___x_1400_; lean_object* v___x_1401_; lean_object* v_impl_1402_; lean_object* v___y_1403_; uint8_t v___y_1404_; 
v___x_1398_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
lean_inc_ref(v___y_1397_);
v___x_1399_ = lean_string_append(v___y_1397_, v___x_1398_);
v___x_1400_ = 1;
v___x_1401_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1401_, 0, v___x_1391_);
lean_ctor_set(v___x_1401_, 1, v_name_1386_);
lean_ctor_set(v___x_1401_, 2, v___x_1399_);
lean_ctor_set_uint8(v___x_1401_, sizeof(void*)*3, v___x_1400_);
v_impl_1402_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_impl_1402_, 0, v___x_1401_);
lean_ctor_set(v_impl_1402_, 1, v___f_1395_);
lean_ctor_set(v_impl_1402_, 2, v___f_1388_);
lean_ctor_set(v_impl_1402_, 3, v___f_1384_);
lean_inc_ref(v_impl_1402_);
{
struct lean_results_1 _res = l_Lean_registerBuiltinAttribute(v_impl_1402_);
v___y_1403_ = _res.v0;
v___y_1404_ = _res.v1;
}
if (v___y_1404_ == 0)
{
uint8_t v_tag_1405_; 
lean_dec(v___y_1403_);
v_tag_1405_ = 0;
struct lean_results_1 _res = {v_impl_1402_, v_tag_1405_};
return _res;
}
else
{
uint8_t v_tag_1406_; 
lean_dec_ref_known(v_impl_1402_, 4);
v_tag_1406_ = 1;
struct lean_results_1 _res = {v___y_1403_, v_tag_1406_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v___x_1409_, lean_object* v___f_1410_, lean_object* v_builtin_1411_, lean_object* v_name_1412_, lean_object* v___y_1413_){
_start:
{
uint8_t v_builtin_boxed_1414_; lean_object* v_res_1415_; 
v_builtin_boxed_1414_ = lean_unbox(v_builtin_1411_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v___x_1409_, v___f_1410_, v_builtin_boxed_1414_, v_name_1412_);
v_res_1415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1415_, 0, _res.v0);
}
return v_res_1415_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1424_; lean_object* v___x_1425_; uint8_t v___x_1426_; lean_object* v___x_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; 
v___f_1424_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__0_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1425_ = lean_box(1);
v___x_1426_ = 1;
v___x_1427_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v___x_1425_, v___f_1424_, v___x_1426_, v___x_1427_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
if (v___y_1429_ == 0)
{
uint8_t v___x_1430_; lean_object* v___x_1431_; 
lean_dec(v___y_1428_);
v___x_1430_ = 0;
v___x_1431_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__4_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
return l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__5_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_(v___x_1425_, v___f_1424_, v___x_1430_, v___x_1431_);
}
else
{
struct lean_results_1 _res = {v___y_1428_, v___y_1429_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_object* v_a_1434_){
_start:
{
lean_object* v_res_1435_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_();
v_res_1435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1435_, 0, _res.v0);
}
return v_res_1435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_1436_, lean_object* v_msg_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(v_msg_1437_, v___y_1438_, v___y_1439_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_1443_, lean_object* v_msg_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0(v_00_u03b1_1443_, v_msg_1444_, v___y_1445_, v___y_1446_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
return v_res_1448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1(lean_object* v_env_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
return l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg(v_env_1449_, v___y_1451_, v___y_1453_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___boxed(lean_object* v_env_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1(v_env_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
v_res_1463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1463_, 0, _res.v0);
}
lean_dec(v___y_1461_);
lean_dec_ref(v___y_1460_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
return v_res_1463_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2(lean_object* v_00_u03b4_1464_, lean_object* v_t_1465_, uint64_t v_k_1466_){
_start:
{
lean_object* v___x_1467_; 
v___x_1467_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v_t_1465_, v_k_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___boxed(lean_object* v_00_u03b4_1468_, lean_object* v_t_1469_, lean_object* v_k_1470_){
_start:
{
uint64_t v_k_boxed_1471_; lean_object* v_res_1472_; 
v_k_boxed_1471_ = lean_unbox_uint64(v_k_1470_);
lean_dec_ref(v_k_1470_);
v_res_1472_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2(v_00_u03b4_1468_, v_t_1469_, v_k_boxed_1471_);
lean_dec(v_t_1469_);
return v_res_1472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4(lean_object* v_00_u03b1_1473_, lean_object* v_name_1474_, uint8_t v_kind_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_){
_start:
{
return l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___redArg(v_name_1474_, v_kind_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4___boxed(lean_object* v_00_u03b1_1483_, lean_object* v_name_1484_, lean_object* v_kind_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
uint8_t v_kind_boxed_1491_; lean_object* v_res_1492_; 
v_kind_boxed_1491_ = lean_unbox(v_kind_1485_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4(v_00_u03b1_1483_, v_name_1484_, v_kind_boxed_1491_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec(v___y_1489_);
lean_dec_ref(v___y_1488_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
return v_res_1492_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5_spec__8(lean_object* v_00_u03b2_1493_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5___redArg(){
_start:
{
lean_object* v___x_1496_; 
v___x_1496_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2);
return v___x_1496_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5___redArg___boxed(lean_object* v___dummy_1497_){
_start:
{
lean_object* v_res_1498_; 
v_res_1498_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5___redArg();
return v_res_1498_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__5(lean_object* v_00_u03b2_1499_){
_start:
{
lean_object* v___x_1500_; 
v___x_1500_ = lean_obj_once(&l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2, &l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2_once, _init_l_Lean_setEnv___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__1___redArg___closed__2);
return v___x_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7(lean_object* v_00_u03b1_1501_, lean_object* v_x_1502_, uint8_t v_when_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
return l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___redArg(v_x_1502_, v_when_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7___boxed(lean_object* v_00_u03b1_1511_, lean_object* v_x_1512_, lean_object* v_when_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_){
_start:
{
uint8_t v_when_boxed_1519_; lean_object* v_res_1520_; 
v_when_boxed_1519_ = lean_unbox(v_when_1513_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7(v_00_u03b1_1511_, v_x_1512_, v_when_boxed_1519_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_);
v_res_1520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1520_, 0, _res.v0);
}
lean_dec(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
return v_res_1520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6(lean_object* v_00_u03b1_1521_, lean_object* v_msg_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
return l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(v_msg_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___boxed(lean_object* v_00_u03b1_1530_, lean_object* v_msg_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6(v_00_u03b1_1530_, v_msg_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v_res_1537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1537_, 0, _res.v0);
}
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
return v_res_1537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11(lean_object* v_00_u03b1_1538_, lean_object* v_x_1539_, uint8_t v_isExporting_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___redArg(v_x_1539_, v_isExporting_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11___boxed(lean_object* v_00_u03b1_1548_, lean_object* v_x_1549_, lean_object* v_isExporting_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
uint8_t v_isExporting_boxed_1556_; lean_object* v_res_1557_; 
v_isExporting_boxed_1556_ = lean_unbox(v_isExporting_1550_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__7_spec__11(v_00_u03b1_1548_, v_x_1549_, v_isExporting_boxed_1556_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
lean_dec(v___y_1552_);
lean_dec_ref(v___y_1551_);
return v_res_1557_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(lean_object* v_a_1558_, lean_object* v_a_1559_){
_start:
{
if (!lean_is_scalar(v_a_1558_))
{
lean_object* v_head_1561_; lean_object* v_tail_1562_; lean_object* v___x_1563_; 
v_head_1561_ = lean_ctor_get(v_a_1558_, 0);
lean_inc(v_head_1561_);
v_tail_1562_ = lean_ctor_get(v_a_1558_, 1);
lean_inc(v_tail_1562_);
lean_dec_ref_known(v_a_1558_, 2);
v___x_1563_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_1559_, v_head_1561_);
v_a_1558_ = v_tail_1562_;
v_a_1559_ = v___x_1563_;
goto _start;
}
else
{
lean_object* v___x_1560_; 
v___x_1560_ = lean_array_to_list(v_a_1559_);
return v___x_1560_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson(lean_object* v_x_1569_){
_start:
{
uint64_t v_hash_1570_; lean_object* v_pos_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v_hash_1570_ = lean_ctor_get_uint64(v_x_1569_, sizeof(void*)*1);
v_pos_1571_ = lean_ctor_get(v_x_1569_, 0);
lean_inc_ref(v_pos_1571_);
lean_dec_ref(v_x_1569_);
v___x_1572_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0));
v___x_1573_ = lean_uint64_to_nat(v_hash_1570_);
v___x_1574_ = l_Lean_bignumToJson(v___x_1573_);
lean_dec(v___x_1573_);
v___x_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1572_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_box(0);
v___x_1577_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1575_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
v___x_1578_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1));
v___x_1579_ = l_Lean_Lsp_instToJsonPosition_toJson(v_pos_1571_);
v___x_1580_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1580_, 0, v___x_1578_);
lean_ctor_set(v___x_1580_, 1, v___x_1579_);
v___x_1581_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1581_, 0, v___x_1580_);
lean_ctor_set(v___x_1581_, 1, v___x_1576_);
v___x_1582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
lean_ctor_set(v___x_1582_, 1, v___x_1576_);
v___x_1583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1577_);
lean_ctor_set(v___x_1583_, 1, v___x_1582_);
v___x_1584_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2));
v___x_1585_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(v___x_1583_, v___x_1584_);
v___x_1586_ = l_Lean_Json_mkObj(v___x_1585_);
lean_dec(v___x_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0(lean_object* v_j_1589_, lean_object* v_k_1590_){
_start:
{
lean_object* v___x_1591_; 
v___x_1591_ = l_Lean_Json_getObjValD(v_j_1589_, v_k_1590_);
return l_Lean_UInt64_fromJson_x3f(v___x_1591_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0___boxed(lean_object* v_j_1594_, lean_object* v_k_1595_){
_start:
{
lean_object* v_res_1596_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0(v_j_1594_, v_k_1595_);
v_res_1596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1596_, 0, _res.v0);
}
lean_dec_ref(v_k_1595_);
lean_dec(v_j_1594_);
return v_res_1596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1(lean_object* v_j_1597_, lean_object* v_k_1598_){
_start:
{
lean_object* v___x_1599_; lean_object* v___y_1600_; uint8_t v___y_1601_; 
v___x_1599_ = l_Lean_Json_getObjValD(v_j_1597_, v_k_1598_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonPosition_fromJson(v___x_1599_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
lean_dec(v___x_1599_);
struct lean_results_1 _res = {v___y_1600_, v___y_1601_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1___boxed(lean_object* v_j_1602_, lean_object* v_k_1603_){
_start:
{
lean_object* v_res_1604_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1(v_j_1602_, v_k_1603_);
v_res_1604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1604_, 0, _res.v0);
}
lean_dec_ref(v_k_1603_);
lean_dec(v_j_1602_);
return v_res_1604_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1610_ = 1;
v___x_1611_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__1));
v___x_1612_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1611_, v___x_1610_);
return v___x_1612_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1613_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1614_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__2);
v___x_1615_ = lean_string_append(v___x_1614_, v___x_1613_);
return v___x_1615_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v___x_1618_ = 1;
v___x_1619_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__4));
v___x_1620_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1619_, v___x_1618_);
return v___x_1620_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1621_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__5);
v___x_1622_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3);
v___x_1623_ = lean_string_append(v___x_1622_, v___x_1621_);
return v___x_1623_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8(void){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; 
v___x_1625_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7));
v___x_1626_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__6);
v___x_1627_ = lean_string_append(v___x_1626_, v___x_1625_);
return v___x_1627_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10(void){
_start:
{
uint8_t v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; 
v___x_1630_ = 1;
v___x_1631_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__9));
v___x_1632_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1631_, v___x_1630_);
return v___x_1632_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11(void){
_start:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1633_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__10);
v___x_1634_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__3);
v___x_1635_ = lean_string_append(v___x_1634_, v___x_1633_);
return v___x_1635_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12(void){
_start:
{
lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1636_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7));
v___x_1637_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__11);
v___x_1638_ = lean_string_append(v___x_1637_, v___x_1636_);
return v___x_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson(lean_object* v_json_1639_){
_start:
{
lean_object* v___x_1640_; lean_object* v___y_1641_; uint8_t v___y_1642_; 
v___x_1640_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__0(v_json_1639_, v___x_1640_);
v___y_1641_ = _res.v0;
v___y_1642_ = _res.v1;
}
if (v___y_1642_ == 0)
{
lean_object* v___x_1643_; lean_object* v___x_1644_; uint8_t v_tag_1645_; 
v___x_1643_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__8);
v___x_1644_ = lean_string_append(v___x_1643_, v___y_1641_);
lean_dec(v___y_1641_);
v_tag_1645_ = 0;
struct lean_results_1 _res = {v___x_1644_, v_tag_1645_};
return _res;
}
else
{
lean_object* v___x_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
v___x_1646_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson_spec__1(v_json_1639_, v___x_1646_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v___x_1649_; lean_object* v___x_1650_; uint8_t v_tag_1651_; 
lean_dec(v___y_1641_);
v___x_1649_ = lean_obj_once(&l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12, &l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12_once, _init_l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__12);
v___x_1650_ = lean_string_append(v___x_1649_, v___y_1647_);
lean_dec(v___y_1647_);
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___x_1650_, v_tag_1651_};
return _res;
}
else
{
lean_object* v___x_1652_; uint64_t v___x_1653_; uint8_t v_tag_1654_; 
v___x_1652_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1652_, 0, v___y_1647_);
v___x_1653_ = lean_unbox_uint64(v___y_1641_);
lean_dec(v___y_1641_);
lean_ctor_set_uint64(v___x_1652_, sizeof(void*)*1, v___x_1653_);
v_tag_1654_ = 1;
struct lean_results_1 _res = {v___x_1652_, v_tag_1654_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___boxed(lean_object* v_json_1655_){
_start:
{
lean_object* v_res_1656_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson(v_json_1655_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v_json_1655_);
return v_res_1656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonWidgetSource_toJson(lean_object* v_x_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1663_ = ((lean_object*)(l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0));
v___x_1664_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1664_, 0, v_x_1662_);
v___x_1665_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1665_, 0, v___x_1663_);
lean_ctor_set(v___x_1665_, 1, v___x_1664_);
v___x_1666_ = lean_box(0);
v___x_1667_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
v___x_1668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
lean_ctor_set(v___x_1668_, 1, v___x_1666_);
v___x_1669_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2));
v___x_1670_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(v___x_1668_, v___x_1669_);
v___x_1671_ = l_Lean_Json_mkObj(v___x_1670_);
lean_dec(v___x_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(lean_object* v_j_1674_, lean_object* v_k_1675_){
_start:
{
lean_object* v___x_1676_; lean_object* v___y_1677_; uint8_t v___y_1678_; 
v___x_1676_ = l_Lean_Json_getObjValD(v_j_1674_, v_k_1675_);
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v___x_1676_);
v___y_1677_ = _res.v0;
v___y_1678_ = _res.v1;
}
lean_dec(v___x_1676_);
struct lean_results_1 _res = {v___y_1677_, v___y_1678_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0___boxed(lean_object* v_j_1679_, lean_object* v_k_1680_){
_start:
{
lean_object* v_res_1681_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(v_j_1679_, v_k_1680_);
v_res_1681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1681_, 0, _res.v0);
}
lean_dec_ref(v_k_1680_);
lean_dec(v_j_1679_);
return v_res_1681_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2(void){
_start:
{
uint8_t v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; 
v___x_1687_ = 1;
v___x_1688_ = ((lean_object*)(l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__1));
v___x_1689_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1688_, v___x_1687_);
return v___x_1689_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3(void){
_start:
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; 
v___x_1690_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_1691_ = lean_obj_once(&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2, &l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2_once, _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__2);
v___x_1692_ = lean_string_append(v___x_1691_, v___x_1690_);
return v___x_1692_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5(void){
_start:
{
uint8_t v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1695_ = 1;
v___x_1696_ = ((lean_object*)(l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__4));
v___x_1697_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1696_, v___x_1695_);
return v___x_1697_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6(void){
_start:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; 
v___x_1698_ = lean_obj_once(&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5, &l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5_once, _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__5);
v___x_1699_ = lean_obj_once(&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3, &l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3_once, _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__3);
v___x_1700_ = lean_string_append(v___x_1699_, v___x_1698_);
return v___x_1700_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7(void){
_start:
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; 
v___x_1701_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7));
v___x_1702_ = lean_obj_once(&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6, &l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6_once, _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__6);
v___x_1703_ = lean_string_append(v___x_1702_, v___x_1701_);
return v___x_1703_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonWidgetSource_fromJson(lean_object* v_json_1704_){
_start:
{
lean_object* v___x_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; 
v___x_1705_ = ((lean_object*)(l_Lean_Widget_instToJsonWidgetSource_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(v_json_1704_, v___x_1705_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
if (v___y_1707_ == 0)
{
lean_object* v___x_1708_; lean_object* v___x_1709_; uint8_t v_tag_1710_; 
v___x_1708_ = lean_obj_once(&l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7, &l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7_once, _init_l_Lean_Widget_instFromJsonWidgetSource_fromJson___closed__7);
v___x_1709_ = lean_string_append(v___x_1708_, v___y_1706_);
lean_dec(v___y_1706_);
v_tag_1710_ = 0;
struct lean_results_1 _res = {v___x_1709_, v_tag_1710_};
return _res;
}
else
{
uint8_t v_tag_1711_; 
v_tag_1711_ = 1;
struct lean_results_1 _res = {v___y_1706_, v_tag_1711_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonWidgetSource_fromJson___boxed(lean_object* v_json_1712_){
_start:
{
lean_object* v_res_1713_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonWidgetSource_fromJson(v_json_1712_);
v_res_1713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1713_, 0, _res.v0);
}
lean_dec(v_json_1712_);
return v_res_1713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0(lean_object* v___y_1716_){
_start:
{
lean_object* v_doc_1718_; uint8_t v_tag_1719_; 
v_doc_1718_ = lean_ctor_get(v___y_1716_, 1);
v_tag_1719_ = 0;
lean_inc_ref(v_doc_1718_);
struct lean_results_1 _res = {v_doc_1718_, v_tag_1719_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0___boxed(lean_object* v___y_1720_, lean_object* v___y_1721_){
_start:
{
lean_object* v_res_1722_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0(v___y_1720_);
v_res_1722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1722_, 0, _res.v0);
}
lean_dec_ref(v___y_1720_);
return v_res_1722_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg(uint64_t v_k_1723_, lean_object* v_t_1724_){
_start:
{
if (!lean_is_scalar(v_t_1724_))
{
lean_object* v_k_1725_; lean_object* v_l_1726_; lean_object* v_r_1727_; uint64_t v___x_1728_; uint8_t v___x_1729_; 
v_k_1725_ = lean_ctor_get(v_t_1724_, 1);
v_l_1726_ = lean_ctor_get(v_t_1724_, 3);
v_r_1727_ = lean_ctor_get(v_t_1724_, 4);
v___x_1728_ = lean_unbox_uint64(v_k_1725_);
v___x_1729_ = lean_uint64_dec_lt(v_k_1723_, v___x_1728_);
if (v___x_1729_ == 0)
{
uint64_t v___x_1730_; uint8_t v___x_1731_; 
v___x_1730_ = lean_unbox_uint64(v_k_1725_);
v___x_1731_ = lean_uint64_dec_eq(v_k_1723_, v___x_1730_);
if (v___x_1731_ == 0)
{
v_t_1724_ = v_r_1727_;
goto _start;
}
else
{
return v___x_1731_;
}
}
else
{
v_t_1724_ = v_l_1726_;
goto _start;
}
}
else
{
uint8_t v___x_1734_; 
v___x_1734_ = 0;
return v___x_1734_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg___boxed(lean_object* v_k_1735_, lean_object* v_t_1736_){
_start:
{
uint64_t v_k_boxed_1737_; uint8_t v_res_1738_; lean_object* v_r_1739_; 
v_k_boxed_1737_ = lean_unbox_uint64(v_k_1735_);
lean_dec_ref(v_k_1735_);
v_res_1738_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg(v_k_boxed_1737_, v_t_1736_);
lean_dec(v_t_1736_);
v_r_1739_ = lean_box(v_res_1738_);
return v_r_1739_;
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_getWidgetSource___lam__0(lean_object* v___x_1740_, uint64_t v_hash_1741_, lean_object* v_s_1742_){
_start:
{
lean_object* v___x_1743_; uint8_t v___x_1744_; 
v___x_1743_ = l_Lean_Server_Snapshots_Snapshot_endPos(v_s_1742_);
v___x_1744_ = lean_nat_dec_le(v___x_1740_, v___x_1743_);
lean_dec(v___x_1743_);
if (v___x_1744_ == 0)
{
lean_object* v___x_1745_; lean_object* v_toEnvExtension_1746_; lean_object* v_asyncMode_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v_state_1752_; lean_object* v_snd_1753_; lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1745_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
v_toEnvExtension_1746_ = lean_ctor_get(v___x_1745_, 0);
v_asyncMode_1747_ = lean_ctor_get(v_toEnvExtension_1746_, 2);
v___x_1748_ = l_Lean_Server_Snapshots_Snapshot_env(v_s_1742_);
v___x_1749_ = lean_box(0);
v___x_1750_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1751_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1750_, v_toEnvExtension_1746_, v___x_1748_, v_asyncMode_1747_, v___x_1749_, v___x_1744_);
lean_dec_ref(v___x_1748_);
v_state_1752_ = lean_ctor_get(v___x_1751_, 1);
lean_inc(v_state_1752_);
lean_dec(v___x_1751_);
v_snd_1753_ = lean_ctor_get(v_state_1752_, 1);
lean_inc(v_snd_1753_);
lean_dec(v_state_1752_);
v___x_1754_ = lean_thunk_get_own(v_snd_1753_);
lean_dec(v_snd_1753_);
v___x_1755_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg(v_hash_1741_, v___x_1754_);
lean_dec(v___x_1754_);
return v___x_1755_;
}
else
{
return v___x_1744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__0___boxed(lean_object* v___x_1756_, lean_object* v_hash_1757_, lean_object* v_s_1758_){
_start:
{
uint64_t v_hash_boxed_1759_; uint8_t v_res_1760_; lean_object* v_r_1761_; 
v_hash_boxed_1759_ = lean_unbox_uint64(v_hash_1757_);
lean_dec_ref(v_hash_1757_);
v_res_1760_ = l_Lean_Widget_getWidgetSource___lam__0(v___x_1756_, v_hash_boxed_1759_, v_s_1758_);
lean_dec_ref(v_s_1758_);
lean_dec(v___x_1756_);
v_r_1761_ = lean_box(v_res_1760_);
return v_r_1761_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__1(lean_object* v___x_1762_, lean_object* v___y_1763_){
_start:
{
uint8_t v_tag_1765_; 
v_tag_1765_ = 1;
struct lean_results_1 _res = {v___x_1762_, v_tag_1765_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__1___boxed(lean_object* v___x_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v_res_1769_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgetSource___lam__1(v___x_1766_, v___y_1767_);
v_res_1769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1769_, 0, _res.v0);
}
lean_dec_ref(v___y_1767_);
return v_res_1769_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__2(lean_object* v_snd_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v___y_1779_; uint8_t v___y_1780_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalModuleUnsafe(v_snd_1770_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
v___y_1779_ = _res.v0;
v___y_1780_ = _res.v1;
}
if (v___y_1780_ == 0)
{
lean_object* v_javascript_1781_; lean_object* v___x_1782_; uint8_t v_tag_1783_; 
v_javascript_1781_ = lean_ctor_get(v___y_1779_, 0);
lean_inc_ref(v_javascript_1781_);
lean_dec(v___y_1779_);
v___x_1782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1782_, 0, v_javascript_1781_);
v_tag_1783_ = 0;
struct lean_results_1 _res = {v___x_1782_, v_tag_1783_};
return _res;
}
else
{
uint8_t v_tag_1784_; 
v_tag_1784_ = 1;
struct lean_results_1 _res = {v___y_1779_, v_tag_1784_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__2___boxed(lean_object* v_snd_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v_res_1794_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgetSource___lam__2(v_snd_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_);
v_res_1794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1794_, 0, _res.v0);
}
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec_ref(v___y_1789_);
lean_dec(v___y_1788_);
lean_dec_ref(v___y_1787_);
lean_dec_ref(v___y_1786_);
return v_res_1794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource___lam__3(uint64_t v_hash_1795_, lean_object* v___x_1796_, lean_object* v_snap_1797_, lean_object* v___y_1798_){
_start:
{
lean_object* v___x_1800_; lean_object* v_toEnvExtension_1801_; lean_object* v_asyncMode_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; uint8_t v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v_state_1808_; lean_object* v_snd_1809_; lean_object* v___x_1810_; lean_object* v___x_1811_; 
v___x_1800_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
v_toEnvExtension_1801_ = lean_ctor_get(v___x_1800_, 0);
v_asyncMode_1802_ = lean_ctor_get(v_toEnvExtension_1801_, 2);
v___x_1803_ = l_Lean_Server_Snapshots_Snapshot_env(v_snap_1797_);
v___x_1804_ = lean_box(0);
v___x_1805_ = 0;
v___x_1806_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_1807_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1806_, v_toEnvExtension_1801_, v___x_1803_, v_asyncMode_1802_, v___x_1804_, v___x_1805_);
lean_dec_ref(v___x_1803_);
v_state_1808_ = lean_ctor_get(v___x_1807_, 1);
lean_inc(v_state_1808_);
lean_dec(v___x_1807_);
v_snd_1809_ = lean_ctor_get(v_state_1808_, 1);
lean_inc(v_snd_1809_);
lean_dec(v_state_1808_);
v___x_1810_ = lean_thunk_get_own(v_snd_1809_);
lean_dec(v_snd_1809_);
v___x_1811_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_1810_, v_hash_1795_);
lean_dec(v___x_1810_);
if (lean_obj_tag(v___x_1811_) == 1)
{
lean_object* v_val_1812_; lean_object* v_snd_1813_; lean_object* v___f_1814_; 
lean_dec_ref(v___x_1796_);
v_val_1812_ = lean_ctor_get(v___x_1811_, 0);
lean_inc(v_val_1812_);
lean_dec_ref_known(v___x_1811_, 1);
v_snd_1813_ = lean_ctor_get(v_val_1812_, 1);
lean_inc(v_snd_1813_);
lean_dec(v_val_1812_);
v___f_1814_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgetSource___lam__2___boxed), 9, 1);
lean_closure_set(v___f_1814_, 0, v_snd_1813_);
return l_Lean_Server_RequestM_runTermElabM___redArg(v_snap_1797_, v___f_1814_, v___y_1798_);
}
else
{
uint8_t v_tag_1817_; 
lean_dec(v___x_1811_);
lean_dec_ref(v_snap_1797_);
v_tag_1817_ = 1;
struct lean_results_1 _res = {v___x_1796_, v_tag_1817_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___lam__3___boxed(lean_object* v_hash_1818_, lean_object* v___x_1819_, lean_object* v_snap_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_){
_start:
{
uint64_t v_hash_boxed_1823_; lean_object* v_res_1824_; 
v_hash_boxed_1823_ = lean_unbox_uint64(v_hash_1818_);
lean_dec_ref(v_hash_1818_);
{
struct lean_results_1 _res = l_Lean_Widget_getWidgetSource___lam__3(v_hash_boxed_1823_, v___x_1819_, v_snap_1820_, v___y_1821_);
v_res_1824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1824_, 0, _res.v0);
}
lean_dec_ref(v___y_1821_);
return v_res_1824_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgetSource(lean_object* v_args_1827_, lean_object* v_a_1828_){
_start:
{
lean_object* v___x_1830_; lean_object* v___x_1831_; uint64_t v_hash_1832_; lean_object* v_pos_1833_; lean_object* v___x_1834_; 
v___x_1830_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef;
v___x_1831_ = lean_st_ref_get(v___x_1830_);
v_hash_1832_ = lean_ctor_get_uint64(v_args_1827_, sizeof(void*)*1);
v_pos_1833_ = lean_ctor_get(v_args_1827_, 0);
lean_inc_ref(v_pos_1833_);
lean_dec_ref(v_args_1827_);
v___x_1834_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_1831_, v_hash_1832_);
lean_dec(v___x_1831_);
if (lean_obj_tag(v___x_1834_) == 1)
{
lean_object* v_val_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1846_; 
lean_dec_ref(v_pos_1833_);
v_val_1835_ = lean_ctor_get(v___x_1834_, 0);
v_isSharedCheck_1846_ = !lean_is_exclusive(v___x_1834_);
if (v_isSharedCheck_1846_ == 0)
{
v___x_1837_ = v___x_1834_;
v_isShared_1838_ = v_isSharedCheck_1846_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_val_1835_);
lean_dec(v___x_1834_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1846_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v_snd_1839_; lean_object* v_javascript_1840_; lean_object* v___x_1842_; 
v_snd_1839_ = lean_ctor_get(v_val_1835_, 1);
lean_inc(v_snd_1839_);
lean_dec(v_val_1835_);
v_javascript_1840_ = lean_ctor_get(v_snd_1839_, 0);
lean_inc_ref(v_javascript_1840_);
lean_dec(v_snd_1839_);
if (v_isShared_1838_ == 0)
{
lean_ctor_set(v___x_1837_, 0, v_javascript_1840_);
v___x_1842_ = v___x_1837_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1845_; 
v_reuseFailAlloc_1845_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1845_, 0, v_javascript_1840_);
v___x_1842_ = v_reuseFailAlloc_1845_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
lean_object* v___x_1843_; uint8_t v_tag_1844_; 
v___x_1843_ = lean_task_pure(v___x_1842_);
v_tag_1844_ = 0;
struct lean_results_1 _res = {v___x_1843_, v_tag_1844_};
return _res;
}
}
}
else
{
lean_object* v___y_1847_; uint8_t v___y_1848_; lean_object* v_toEditableDocumentCore_1849_; lean_object* v_meta_1850_; lean_object* v_text_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___f_1854_; uint8_t v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___f_1863_; lean_object* v___x_1864_; lean_object* v___f_1865_; 
lean_dec(v___x_1834_);
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0(v_a_1828_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
v_toEditableDocumentCore_1849_ = lean_ctor_get(v___y_1847_, 0);
v_meta_1850_ = lean_ctor_get(v_toEditableDocumentCore_1849_, 0);
v_text_1851_ = lean_ctor_get(v_meta_1850_, 3);
v___x_1852_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_1851_, v_pos_1833_);
v___x_1853_ = lean_box_uint64(v_hash_1832_);
v___f_1854_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgetSource___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1854_, 0, v___x_1852_);
lean_closure_set(v___f_1854_, 1, v___x_1853_);
v___x_1855_ = 3;
v___x_1856_ = ((lean_object*)(l_Lean_Widget_getWidgetSource___closed__0));
v___x_1857_ = lean_uint64_to_nat(v_hash_1832_);
v___x_1858_ = l_Nat_reprFast(v___x_1857_);
lean_dec(v___x_1857_);
v___x_1859_ = lean_string_append(v___x_1856_, v___x_1858_);
lean_dec_ref(v___x_1858_);
v___x_1860_ = ((lean_object*)(l_Lean_Widget_getWidgetSource___closed__1));
v___x_1861_ = lean_string_append(v___x_1859_, v___x_1860_);
v___x_1862_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1862_, 0, v___x_1861_);
lean_ctor_set_uint8(v___x_1862_, sizeof(void*)*1, v___x_1855_);
lean_inc_ref(v___x_1862_);
v___f_1863_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgetSource___lam__1___boxed), 3, 1);
lean_closure_set(v___f_1863_, 0, v___x_1862_);
v___x_1864_ = lean_box_uint64(v_hash_1832_);
v___f_1865_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgetSource___lam__3___boxed), 5, 2);
lean_closure_set(v___f_1865_, 0, v___x_1864_);
lean_closure_set(v___f_1865_, 1, v___x_1862_);
return l_Lean_Server_RequestM_withWaitFindSnap___redArg(v___y_1847_, v___f_1854_, v___f_1863_, v___f_1865_, v_a_1828_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgetSource___boxed(lean_object* v_args_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v_res_1871_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgetSource(v_args_1868_, v_a_1869_);
v_res_1871_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1871_, 0, _res.v0);
}
lean_dec_ref(v_a_1869_);
return v_res_1871_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1(lean_object* v_00_u03b2_1872_, uint64_t v_k_1873_, lean_object* v_t_1874_){
_start:
{
uint8_t v___x_1875_; 
v___x_1875_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___redArg(v_k_1873_, v_t_1874_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1___boxed(lean_object* v_00_u03b2_1876_, lean_object* v_k_1877_, lean_object* v_t_1878_){
_start:
{
uint64_t v_k_boxed_1879_; uint8_t v_res_1880_; lean_object* v_r_1881_; 
v_k_boxed_1879_ = lean_unbox_uint64(v_k_1877_);
lean_dec_ref(v_k_1877_);
v_res_1880_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Widget_getWidgetSource_spec__1(v_00_u03b2_1876_, v_k_boxed_1879_, v_t_1878_);
lean_dec(v_t_1878_);
v_r_1881_ = lean_box(v_res_1880_);
return v_r_1881_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_1882_, lean_object* v_k_1883_, uint8_t v_miss_1884_, size_t v_i_1885_){
_start:
{
size_t v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = lean_array_size(v_keys_1882_);
v___x_1887_ = lean_usize_dec_lt(v_i_1885_, v___x_1886_);
if (v___x_1887_ == 0)
{
return v_miss_1884_;
}
else
{
lean_object* v_key_1888_; uint8_t v___x_1889_; 
v_key_1888_ = lean_array_uget_borrowed(v_keys_1882_, v_i_1885_);
v___x_1889_ = lean_name_eq(v_k_1883_, v_key_1888_);
if (v___x_1889_ == 0)
{
size_t v___x_1890_; size_t v___x_1891_; 
v___x_1890_ = ((size_t)1ULL);
v___x_1891_ = lean_usize_add(v_i_1885_, v___x_1890_);
v_i_1885_ = v___x_1891_;
goto _start;
}
else
{
return v___x_1889_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_1893_, lean_object* v_k_1894_, lean_object* v_miss_1895_, lean_object* v_i_1896_){
_start:
{
uint8_t v_miss_boxed_1897_; size_t v_i_boxed_1898_; uint8_t v_res_1899_; lean_object* v_r_1900_; 
v_miss_boxed_1897_ = lean_unbox(v_miss_1895_);
v_i_boxed_1898_ = lean_unbox_usize(v_i_1896_);
lean_dec(v_i_1896_);
v_res_1899_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_keys_1893_, v_k_1894_, v_miss_boxed_1897_, v_i_boxed_1898_);
lean_dec(v_k_1894_);
lean_dec_ref(v_keys_1893_);
v_r_1900_ = lean_box(v_res_1899_);
return v_r_1900_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(lean_object* v_x_1901_, size_t v_x_1902_, lean_object* v_x_1903_){
_start:
{
if (lean_ptr_tag(v_x_1901_) == 0)
{
lean_object* v_es_1904_; lean_object* v___x_1905_; size_t v___x_1906_; size_t v___x_1907_; lean_object* v_j_1908_; lean_object* v___x_1909_; 
v_es_1904_ = lean_ctor_get(v_x_1901_, 0);
v___x_1905_ = lean_box(2);
v___x_1906_ = ((size_t)31ULL);
v___x_1907_ = lean_usize_land(v_x_1902_, v___x_1906_);
v_j_1908_ = lean_usize_to_nat(v___x_1907_);
v___x_1909_ = lean_array_get_borrowed(v___x_1905_, v_es_1904_, v_j_1908_);
lean_dec(v_j_1908_);
switch(lean_obj_tag(v___x_1909_))
{
case 0:
{
lean_object* v_key_1910_; uint8_t v___x_1911_; 
v_key_1910_ = lean_ctor_get(v___x_1909_, 0);
v___x_1911_ = lean_name_eq(v_x_1903_, v_key_1910_);
return v___x_1911_;
}
case 1:
{
lean_object* v_node_1912_; size_t v___x_1913_; size_t v___x_1914_; 
v_node_1912_ = lean_ctor_get(v___x_1909_, 0);
v___x_1913_ = ((size_t)5ULL);
v___x_1914_ = lean_usize_shift_right(v_x_1902_, v___x_1913_);
v_x_1901_ = v_node_1912_;
v_x_1902_ = v___x_1914_;
goto _start;
}
case 2:
{
uint8_t v___x_1916_; 
v___x_1916_ = 0;
return v___x_1916_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1917_; uint8_t v___x_1918_; size_t v_i_1919_; uint8_t v___x_1920_; 
v_ks_1917_ = lean_ctor_get(v_x_1901_, 0);
v___x_1918_ = 0;
v_i_1919_ = ((size_t)0ULL);
v___x_1920_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_ks_1917_, v_x_1903_, v___x_1918_, v_i_1919_);
return v___x_1920_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1921_, lean_object* v_x_1922_, lean_object* v_x_1923_){
_start:
{
size_t v_x_848__boxed_1924_; uint8_t v_res_1925_; lean_object* v_r_1926_; 
v_x_848__boxed_1924_ = lean_unbox_usize(v_x_1922_);
lean_dec(v_x_1922_);
v_res_1925_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_x_1921_, v_x_848__boxed_1924_, v_x_1923_);
lean_dec(v_x_1923_);
lean_dec_ref(v_x_1921_);
v_r_1926_ = lean_box(v_res_1925_);
return v_r_1926_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_x_1927_, lean_object* v_x_1928_){
_start:
{
uint64_t v___y_1930_; 
if (lean_obj_tag(v_x_1928_) == 0)
{
uint64_t v___x_1933_; 
v___x_1933_ = 1723ULL;
v___y_1930_ = v___x_1933_;
goto v___jp_1929_;
}
else
{
uint64_t v_hash_1934_; 
v_hash_1934_ = lean_ctor_get_uint64(v_x_1928_, sizeof(void*)*2);
v___y_1930_ = v_hash_1934_;
goto v___jp_1929_;
}
v___jp_1929_:
{
size_t v___x_1931_; uint8_t v___x_1932_; 
v___x_1931_ = lean_uint64_to_usize(v___y_1930_);
v___x_1932_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_x_1927_, v___x_1931_, v_x_1928_);
return v___x_1932_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_x_1935_, lean_object* v_x_1936_){
_start:
{
uint8_t v_res_1937_; lean_object* v_r_1938_; 
v_res_1937_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_1935_, v_x_1936_);
lean_dec(v_x_1936_);
lean_dec_ref(v_x_1935_);
v_r_1938_ = lean_box(v_res_1937_);
return v_r_1938_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8___redArg(lean_object* v_x_1939_, lean_object* v_x_1940_, lean_object* v_x_1941_, lean_object* v_x_1942_){
_start:
{
lean_object* v_ks_1943_; lean_object* v_vs_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1968_; 
v_ks_1943_ = lean_ctor_get(v_x_1939_, 0);
v_vs_1944_ = lean_ctor_get(v_x_1939_, 1);
v_isSharedCheck_1968_ = !lean_is_exclusive(v_x_1939_);
if (v_isSharedCheck_1968_ == 0)
{
v___x_1946_ = v_x_1939_;
v_isShared_1947_ = v_isSharedCheck_1968_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_vs_1944_);
lean_inc(v_ks_1943_);
lean_dec(v_x_1939_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1968_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1948_; uint8_t v___x_1949_; 
v___x_1948_ = lean_array_get_size(v_ks_1943_);
v___x_1949_ = lean_nat_dec_lt(v_x_1940_, v___x_1948_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1953_; 
lean_dec(v_x_1940_);
v___x_1950_ = lean_array_push(v_ks_1943_, v_x_1941_);
v___x_1951_ = lean_array_push(v_vs_1944_, v_x_1942_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 1, v___x_1951_);
lean_ctor_set(v___x_1946_, 0, v___x_1950_);
v___x_1953_ = v___x_1946_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1950_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v___x_1951_);
v___x_1953_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
return v___x_1953_;
}
}
else
{
lean_object* v_k_x27_1955_; uint8_t v___x_1956_; 
v_k_x27_1955_ = lean_array_fget_borrowed(v_ks_1943_, v_x_1940_);
v___x_1956_ = lean_name_eq(v_x_1941_, v_k_x27_1955_);
if (v___x_1956_ == 0)
{
lean_object* v___x_1958_; 
if (v_isShared_1947_ == 0)
{
v___x_1958_ = v___x_1946_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_ks_1943_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v_vs_1944_);
v___x_1958_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; 
v___x_1959_ = lean_unsigned_to_nat(1u);
v___x_1960_ = lean_nat_add(v_x_1940_, v___x_1959_);
lean_dec(v_x_1940_);
v_x_1939_ = v___x_1958_;
v_x_1940_ = v___x_1960_;
goto _start;
}
}
else
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1966_; 
v___x_1963_ = lean_array_fset(v_ks_1943_, v_x_1940_, v_x_1941_);
v___x_1964_ = lean_array_fset(v_vs_1944_, v_x_1940_, v_x_1942_);
lean_dec(v_x_1940_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 1, v___x_1964_);
lean_ctor_set(v___x_1946_, 0, v___x_1963_);
v___x_1966_ = v___x_1946_;
goto v_reusejp_1965_;
}
else
{
lean_object* v_reuseFailAlloc_1967_; 
v_reuseFailAlloc_1967_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1967_, 0, v___x_1963_);
lean_ctor_set(v_reuseFailAlloc_1967_, 1, v___x_1964_);
v___x_1966_ = v_reuseFailAlloc_1967_;
goto v_reusejp_1965_;
}
v_reusejp_1965_:
{
return v___x_1966_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7___redArg(lean_object* v_n_1969_, lean_object* v_k_1970_, lean_object* v_v_1971_){
_start:
{
lean_object* v___x_1972_; lean_object* v___x_1973_; 
v___x_1972_ = lean_unsigned_to_nat(0u);
v___x_1973_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8___redArg(v_n_1969_, v___x_1972_, v_k_1970_, v_v_1971_);
return v___x_1973_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1974_; 
v___x_1974_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(lean_object* v_x_1975_, size_t v_x_1976_, size_t v_x_1977_, lean_object* v_x_1978_, lean_object* v_x_1979_){
_start:
{
if (lean_ptr_tag(v_x_1975_) == 0)
{
lean_object* v_es_1980_; size_t v___x_1981_; size_t v___x_1982_; lean_object* v_j_1983_; lean_object* v___x_1984_; uint8_t v___x_1985_; 
v_es_1980_ = lean_ctor_get(v_x_1975_, 0);
v___x_1981_ = ((size_t)31ULL);
v___x_1982_ = lean_usize_land(v_x_1976_, v___x_1981_);
v_j_1983_ = lean_usize_to_nat(v___x_1982_);
v___x_1984_ = lean_array_get_size(v_es_1980_);
v___x_1985_ = lean_nat_dec_lt(v_j_1983_, v___x_1984_);
if (v___x_1985_ == 0)
{
lean_dec(v_j_1983_);
lean_dec(v_x_1979_);
lean_dec(v_x_1978_);
return v_x_1975_;
}
else
{
lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2025_; 
lean_inc_ref(v_es_1980_);
v_isSharedCheck_2025_ = !lean_is_exclusive(v_x_1975_);
if (v_isSharedCheck_2025_ == 0)
{
lean_object* v_unused_2026_; 
v_unused_2026_ = lean_ctor_get(v_x_1975_, 0);
lean_dec(v_unused_2026_);
v___x_1987_ = v_x_1975_;
v_isShared_1988_ = v_isSharedCheck_2025_;
goto v_resetjp_1986_;
}
else
{
lean_dec(v_x_1975_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2025_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v_xs_1989_; lean_object* v_v_1990_; lean_object* v___x_1991_; lean_object* v_xs_x27_1992_; lean_object* v___y_1994_; 
v_xs_1989_ = lean_ensure_exclusive_array(v_es_1980_);
v_v_1990_ = lean_array_fget_borrowed(v_xs_1989_, v_j_1983_);
v___x_1991_ = lean_box(0);
v_xs_x27_1992_ = lean_array_fset_exclusive_no_dec(v_xs_1989_, v_j_1983_, v___x_1991_);
switch(lean_obj_tag(v_v_1990_))
{
case 0:
{
lean_object* v_key_1999_; lean_object* v_val_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2010_; 
v_key_1999_ = lean_ctor_get(v_v_1990_, 0);
v_val_2000_ = lean_ctor_get(v_v_1990_, 1);
v_isSharedCheck_2010_ = !lean_is_exclusive(v_v_1990_);
if (v_isSharedCheck_2010_ == 0)
{
v___x_2002_ = v_v_1990_;
v_isShared_2003_ = v_isSharedCheck_2010_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_val_2000_);
lean_inc(v_key_1999_);
lean_dec(v_v_1990_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2010_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
uint8_t v___x_2004_; 
v___x_2004_ = lean_name_eq(v_x_1978_, v_key_1999_);
if (v___x_2004_ == 0)
{
lean_object* v___x_2005_; lean_object* v___x_2006_; 
lean_del_object(v___x_2002_);
v___x_2005_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1999_, v_val_2000_, v_x_1978_, v_x_1979_);
v___x_2006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2005_);
v___y_1994_ = v___x_2006_;
goto v___jp_1993_;
}
else
{
lean_object* v___x_2008_; 
lean_dec(v_val_2000_);
lean_dec(v_key_1999_);
if (v_isShared_2003_ == 0)
{
lean_ctor_set(v___x_2002_, 1, v_x_1979_);
lean_ctor_set(v___x_2002_, 0, v_x_1978_);
v___x_2008_ = v___x_2002_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2009_; 
v_reuseFailAlloc_2009_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2009_, 0, v_x_1978_);
lean_ctor_set(v_reuseFailAlloc_2009_, 1, v_x_1979_);
v___x_2008_ = v_reuseFailAlloc_2009_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
v___y_1994_ = v___x_2008_;
goto v___jp_1993_;
}
}
}
}
case 1:
{
lean_object* v_node_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2023_; 
v_node_2011_ = lean_ctor_get(v_v_1990_, 0);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_v_1990_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_2013_ = v_v_1990_;
v_isShared_2014_ = v_isSharedCheck_2023_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_node_2011_);
lean_dec(v_v_1990_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2023_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
size_t v___x_2015_; size_t v___x_2016_; size_t v___x_2017_; size_t v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2021_; 
v___x_2015_ = ((size_t)5ULL);
v___x_2016_ = lean_usize_shift_right(v_x_1976_, v___x_2015_);
v___x_2017_ = ((size_t)1ULL);
v___x_2018_ = lean_usize_add(v_x_1977_, v___x_2017_);
v___x_2019_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(v_node_2011_, v___x_2016_, v___x_2018_, v_x_1978_, v_x_1979_);
if (v_isShared_2014_ == 0)
{
lean_ctor_set(v___x_2013_, 0, v___x_2019_);
v___x_2021_ = v___x_2013_;
goto v_reusejp_2020_;
}
else
{
lean_object* v_reuseFailAlloc_2022_; 
v_reuseFailAlloc_2022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2022_, 0, v___x_2019_);
v___x_2021_ = v_reuseFailAlloc_2022_;
goto v_reusejp_2020_;
}
v_reusejp_2020_:
{
v___y_1994_ = v___x_2021_;
goto v___jp_1993_;
}
}
}
case 2:
{
lean_object* v___x_2024_; 
v___x_2024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2024_, 0, v_x_1978_);
lean_ctor_set(v___x_2024_, 1, v_x_1979_);
v___y_1994_ = v___x_2024_;
goto v___jp_1993_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1993_:
{
lean_object* v___x_1995_; lean_object* v___x_1997_; 
v___x_1995_ = lean_array_fset(v_xs_x27_1992_, v_j_1983_, v___y_1994_);
lean_dec(v_j_1983_);
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v___x_1995_);
v___x_1997_ = v___x_1987_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_1998_; 
v_reuseFailAlloc_1998_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1998_, 0, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_1998_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
return v___x_1997_;
}
}
}
}
}
else
{
lean_object* v_ks_2027_; lean_object* v_vs_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2046_; 
v_ks_2027_ = lean_ctor_get(v_x_1975_, 0);
v_vs_2028_ = lean_ctor_get(v_x_1975_, 1);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_x_1975_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2030_ = v_x_1975_;
v_isShared_2031_ = v_isSharedCheck_2046_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_vs_2028_);
lean_inc(v_ks_2027_);
lean_dec(v_x_1975_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2046_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2033_; 
if (v_isShared_2031_ == 0)
{
v___x_2033_ = v___x_2030_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v_ks_2027_);
lean_ctor_set(v_reuseFailAlloc_2045_, 1, v_vs_2028_);
v___x_2033_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v_newNode_2034_; size_t v___x_2035_; uint8_t v___x_2036_; 
v_newNode_2034_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7___redArg(v___x_2033_, v_x_1978_, v_x_1979_);
v___x_2035_ = ((size_t)7ULL);
v___x_2036_ = lean_usize_dec_le(v___x_2035_, v_x_1977_);
if (v___x_2036_ == 0)
{
lean_object* v___x_2037_; lean_object* v___x_2038_; uint8_t v___x_2039_; 
v___x_2037_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2034_);
v___x_2038_ = lean_unsigned_to_nat(4u);
v___x_2039_ = lean_nat_dec_lt(v___x_2037_, v___x_2038_);
lean_dec(v___x_2037_);
if (v___x_2039_ == 0)
{
lean_object* v_ks_2040_; lean_object* v_vs_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v_ks_2040_ = lean_ctor_get(v_newNode_2034_, 0);
lean_inc_ref(v_ks_2040_);
v_vs_2041_ = lean_ctor_get(v_newNode_2034_, 1);
lean_inc_ref(v_vs_2041_);
lean_dec_ref(v_newNode_2034_);
v___x_2042_ = lean_unsigned_to_nat(0u);
v___x_2043_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___closed__0);
v___x_2044_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg(v_x_1977_, v_ks_2040_, v_vs_2041_, v___x_2042_, v___x_2043_);
lean_dec_ref(v_vs_2041_);
lean_dec_ref(v_ks_2040_);
return v___x_2044_;
}
else
{
return v_newNode_2034_;
}
}
else
{
return v_newNode_2034_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg(size_t v_depth_2047_, lean_object* v_keys_2048_, lean_object* v_vals_2049_, lean_object* v_i_2050_, lean_object* v_entries_2051_){
_start:
{
lean_object* v___x_2052_; uint8_t v___x_2053_; 
v___x_2052_ = lean_array_get_size(v_keys_2048_);
v___x_2053_ = lean_nat_dec_lt(v_i_2050_, v___x_2052_);
if (v___x_2053_ == 0)
{
lean_dec(v_i_2050_);
return v_entries_2051_;
}
else
{
lean_object* v_k_2054_; lean_object* v_v_2055_; uint64_t v___y_2057_; 
v_k_2054_ = lean_array_fget_borrowed(v_keys_2048_, v_i_2050_);
v_v_2055_ = lean_array_fget_borrowed(v_vals_2049_, v_i_2050_);
if (lean_obj_tag(v_k_2054_) == 0)
{
uint64_t v___x_2068_; 
v___x_2068_ = 1723ULL;
v___y_2057_ = v___x_2068_;
goto v___jp_2056_;
}
else
{
uint64_t v_hash_2069_; 
v_hash_2069_ = lean_ctor_get_uint64(v_k_2054_, sizeof(void*)*2);
v___y_2057_ = v_hash_2069_;
goto v___jp_2056_;
}
v___jp_2056_:
{
size_t v_h_2058_; size_t v___x_2059_; lean_object* v___x_2060_; size_t v___x_2061_; size_t v___x_2062_; size_t v___x_2063_; size_t v_h_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; 
v_h_2058_ = lean_uint64_to_usize(v___y_2057_);
v___x_2059_ = ((size_t)5ULL);
v___x_2060_ = lean_unsigned_to_nat(1u);
v___x_2061_ = ((size_t)1ULL);
v___x_2062_ = lean_usize_sub(v_depth_2047_, v___x_2061_);
v___x_2063_ = lean_usize_mul(v___x_2059_, v___x_2062_);
v_h_2064_ = lean_usize_shift_right(v_h_2058_, v___x_2063_);
v___x_2065_ = lean_nat_add(v_i_2050_, v___x_2060_);
lean_dec(v_i_2050_);
lean_inc(v_v_2055_);
lean_inc(v_k_2054_);
v___x_2066_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(v_entries_2051_, v_h_2064_, v_depth_2047_, v_k_2054_, v_v_2055_);
v_i_2050_ = v___x_2065_;
v_entries_2051_ = v___x_2066_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg___boxed(lean_object* v_depth_2070_, lean_object* v_keys_2071_, lean_object* v_vals_2072_, lean_object* v_i_2073_, lean_object* v_entries_2074_){
_start:
{
size_t v_depth_boxed_2075_; lean_object* v_res_2076_; 
v_depth_boxed_2075_ = lean_unbox_usize(v_depth_2070_);
lean_dec(v_depth_2070_);
v_res_2076_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg(v_depth_boxed_2075_, v_keys_2071_, v_vals_2072_, v_i_2073_, v_entries_2074_);
lean_dec_ref(v_vals_2072_);
lean_dec_ref(v_keys_2071_);
return v_res_2076_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_x_2077_, lean_object* v_x_2078_, lean_object* v_x_2079_, lean_object* v_x_2080_, lean_object* v_x_2081_){
_start:
{
size_t v_x_983__boxed_2082_; size_t v_x_984__boxed_2083_; lean_object* v_res_2084_; 
v_x_983__boxed_2082_ = lean_unbox_usize(v_x_2078_);
lean_dec(v_x_2078_);
v_x_984__boxed_2083_ = lean_unbox_usize(v_x_2079_);
lean_dec(v_x_2079_);
v_res_2084_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(v_x_2077_, v_x_983__boxed_2082_, v_x_984__boxed_2083_, v_x_2080_, v_x_2081_);
return v_res_2084_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2___redArg(lean_object* v_x_2085_, lean_object* v_x_2086_, lean_object* v_x_2087_){
_start:
{
uint64_t v___y_2089_; 
if (lean_obj_tag(v_x_2086_) == 0)
{
uint64_t v___x_2093_; 
v___x_2093_ = 1723ULL;
v___y_2089_ = v___x_2093_;
goto v___jp_2088_;
}
else
{
uint64_t v_hash_2094_; 
v_hash_2094_ = lean_ctor_get_uint64(v_x_2086_, sizeof(void*)*2);
v___y_2089_ = v_hash_2094_;
goto v___jp_2088_;
}
v___jp_2088_:
{
size_t v___x_2090_; size_t v___x_2091_; lean_object* v___x_2092_; 
v___x_2090_ = lean_uint64_to_usize(v___y_2089_);
v___x_2091_ = ((size_t)1ULL);
v___x_2092_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(v_x_2085_, v___x_2090_, v___x_2091_, v_x_2086_, v_x_2087_);
return v___x_2092_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0(lean_object* v___y_2095_){
_start:
{
lean_inc(v___y_2095_);
return v___y_2095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0___boxed(lean_object* v___y_2096_){
_start:
{
lean_object* v_res_2097_; 
v_res_2097_ = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__0(v___y_2096_);
lean_dec(v___y_2096_);
return v_res_2097_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__1(lean_object* v_expireTime_2098_, lean_object* v_x_2099_){
_start:
{
lean_object* v___x_2100_; 
v___x_2100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2100_, 0, v_x_2099_);
lean_ctor_set(v___x_2100_, 1, v_expireTime_2098_);
return v___x_2100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2(lean_object* v_val_2101_, lean_object* v___f_2102_, lean_object* v_x_2103_, lean_object* v___y_2104_){
_start:
{
if (lean_ptr_tag(v_x_2103_) == 0)
{
lean_object* v_a_2106_; uint8_t v_tag_2107_; 
lean_dec_ref(v___f_2102_);
v_a_2106_ = lean_ctor_get(v_x_2103_, 0);
lean_inc(v_a_2106_);
lean_dec_ref_known(v_x_2103_, 1);
v_tag_2107_ = 1;
struct lean_results_1 _res = {v_a_2106_, v_tag_2107_};
return _res;
}
else
{
lean_object* v_a_2108_; lean_object* v___x_2109_; lean_object* v_objects_2110_; lean_object* v_expireTime_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2125_; 
v_a_2108_ = lean_ctor_get(v_x_2103_, 0);
lean_inc(v_a_2108_);
lean_dec_ref_known(v_x_2103_, 1);
v___x_2109_ = lean_st_ref_take(v_val_2101_);
v_objects_2110_ = lean_ctor_get(v___x_2109_, 0);
v_expireTime_2111_ = lean_ctor_get(v___x_2109_, 1);
v_isSharedCheck_2125_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2125_ == 0)
{
v___x_2113_ = v___x_2109_;
v_isShared_2114_ = v_isSharedCheck_2125_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_expireTime_2111_);
lean_inc(v_objects_2110_);
lean_dec(v___x_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2125_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___f_2115_; lean_object* v___x_2116_; lean_object* v___x_2118_; 
v___f_2115_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__1), 2, 1);
lean_closure_set(v___f_2115_, 0, v_expireTime_2111_);
v___x_2116_ = l_Lean_Widget_instToJsonWidgetSource_toJson(v_a_2108_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v_objects_2110_);
lean_ctor_set(v___x_2113_, 0, v___x_2116_);
v___x_2118_ = v___x_2113_;
goto v_reusejp_2117_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2116_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_objects_2110_);
v___x_2118_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2117_;
}
v_reusejp_2117_:
{
lean_object* v___x_2119_; lean_object* v_fst_2120_; lean_object* v_snd_2121_; lean_object* v___x_2122_; uint8_t v_tag_2123_; 
v___x_2119_ = l_Prod_map___redArg(v___f_2102_, v___f_2115_, v___x_2118_);
v_fst_2120_ = lean_ctor_get(v___x_2119_, 0);
lean_inc(v_fst_2120_);
v_snd_2121_ = lean_ctor_get(v___x_2119_, 1);
lean_inc(v_snd_2121_);
lean_dec_ref(v___x_2119_);
v___x_2122_ = lean_st_ref_put(v_val_2101_, v_snd_2121_);
v_tag_2123_ = 0;
struct lean_results_1 _res = {v_fst_2120_, v_tag_2123_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2___boxed(lean_object* v_val_2126_, lean_object* v___f_2127_, lean_object* v_x_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_){
_start:
{
lean_object* v_res_2131_; 
{
struct lean_results_1 _res = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2(v_val_2126_, v___f_2127_, v_x_2128_, v___y_2129_);
v_res_2131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2131_, 0, _res.v0);
}
lean_dec_ref(v___y_2129_);
lean_dec(v_val_2126_);
return v_res_2131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3(lean_object* v___f_2139_, lean_object* v_method_2140_, lean_object* v_handler_2141_, uint64_t v_seshId_2142_, lean_object* v_j_2143_, lean_object* v___y_2144_){
_start:
{
lean_object* v_rpcSessions_2146_; lean_object* v___x_2147_; 
v_rpcSessions_2146_ = lean_ctor_get(v___y_2144_, 0);
v___x_2147_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v_rpcSessions_2146_, v_seshId_2142_);
if (lean_obj_tag(v___x_2147_) == 1)
{
lean_object* v_val_2148_; lean_object* v___f_2149_; lean_object* v___x_2150_; lean_object* v___y_2151_; uint8_t v___y_2152_; 
v_val_2148_ = lean_ctor_get(v___x_2147_, 0);
lean_inc_n(v_val_2148_, 2);
lean_dec_ref_known(v___x_2147_, 1);
v___f_2149_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__2___boxed), 5, 2);
lean_closure_set(v___f_2149_, 0, v_val_2148_);
lean_closure_set(v___f_2149_, 1, v___f_2139_);
v___x_2150_ = lean_st_ref_get(v_val_2148_);
lean_dec(v_val_2148_);
lean_dec(v___x_2150_);
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson(v_j_2143_);
v___y_2151_ = _res.v0;
v___y_2152_ = _res.v1;
}
if (v___y_2152_ == 0)
{
uint8_t v___x_2153_; lean_object* v___x_2154_; uint8_t v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; uint8_t v_tag_2166_; 
lean_dec_ref(v___f_2149_);
lean_dec_ref(v_handler_2141_);
v___x_2153_ = 3;
v___x_2154_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__0));
v___x_2155_ = 1;
v___x_2156_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_method_2140_, v___x_2155_);
v___x_2157_ = lean_string_append(v___x_2154_, v___x_2156_);
lean_dec_ref(v___x_2156_);
v___x_2158_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__1));
v___x_2159_ = lean_string_append(v___x_2157_, v___x_2158_);
v___x_2160_ = l_Lean_Json_compress(v_j_2143_);
v___x_2161_ = lean_string_append(v___x_2159_, v___x_2160_);
lean_dec_ref(v___x_2160_);
v___x_2162_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__2));
v___x_2163_ = lean_string_append(v___x_2161_, v___x_2162_);
v___x_2164_ = lean_string_append(v___x_2163_, v___y_2151_);
lean_dec(v___y_2151_);
v___x_2165_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2165_, 0, v___x_2164_);
lean_ctor_set_uint8(v___x_2165_, sizeof(void*)*1, v___x_2153_);
v_tag_2166_ = 1;
struct lean_results_1 _res = {v___x_2165_, v_tag_2166_};
return _res;
}
else
{
lean_object* v___x_2167_; 
lean_dec(v_j_2143_);
lean_dec(v_method_2140_);
lean_inc_ref(v___y_2144_);
v___x_2167_ = lean_apply_3(v_handler_2141_, v___y_2151_, v___y_2144_, lean_box(0));
if (lean_ptr_tag(v___x_2167_) == 0)
{
lean_object* v_a_2168_; 
v_a_2168_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_a_2168_);
lean_dec_ref_known(v___x_2167_, 1);
return l_Lean_Server_RequestM_mapTaskCheap___redArg(v_a_2168_, v___f_2149_, v___y_2144_);
}
else
{
lean_object* v_a_2171_; uint8_t v_tag_2172_; 
lean_dec_ref(v___f_2149_);
v_a_2171_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_a_2171_);
lean_dec_ref_known(v___x_2167_, 1);
v_tag_2172_ = 1;
struct lean_results_1 _res = {v_a_2171_, v_tag_2172_};
return _res;
}
}
}
else
{
lean_object* v___x_2173_; uint8_t v_tag_2174_; 
lean_dec(v___x_2147_);
lean_dec(v_j_2143_);
lean_dec_ref(v_handler_2141_);
lean_dec(v_method_2140_);
lean_dec_ref(v___f_2139_);
v___x_2173_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__4));
v_tag_2174_ = 1;
struct lean_results_1 _res = {v___x_2173_, v_tag_2174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___boxed(lean_object* v___f_2175_, lean_object* v_method_2176_, lean_object* v_handler_2177_, lean_object* v_seshId_2178_, lean_object* v_j_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
uint64_t v_seshId_boxed_2182_; lean_object* v_res_2183_; 
v_seshId_boxed_2182_ = lean_unbox_uint64(v_seshId_2178_);
lean_dec_ref(v_seshId_2178_);
{
struct lean_results_1 _res = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3(v___f_2175_, v_method_2176_, v_handler_2177_, v_seshId_boxed_2182_, v_j_2179_, v___y_2180_);
v_res_2183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2183_, 0, _res.v0);
}
lean_dec_ref(v___y_2180_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_method_2185_, lean_object* v_handler_2186_){
_start:
{
lean_object* v___f_2187_; lean_object* v___f_2188_; 
v___f_2187_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___closed__0));
v___f_2188_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___boxed), 7, 3);
lean_closure_set(v___f_2188_, 0, v___f_2187_);
lean_closure_set(v___f_2188_, 1, v_method_2185_);
lean_closure_set(v___f_2188_, 2, v_handler_2186_);
return v___f_2188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0(lean_object* v_method_2193_, lean_object* v_handler_2194_){
_start:
{
lean_object* v___x_2196_; uint8_t v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v_errMsg_2201_; uint8_t v___x_2202_; 
v___x_2196_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__0));
v___x_2197_ = 1;
lean_inc(v_method_2193_);
v___x_2198_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_method_2193_, v___x_2197_);
v___x_2199_ = lean_string_append(v___x_2196_, v___x_2198_);
lean_dec_ref(v___x_2198_);
v___x_2200_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1));
v_errMsg_2201_ = lean_string_append(v___x_2199_, v___x_2200_);
v___x_2202_ = l_Lean_initializing();
if (v___x_2202_ == 0)
{
lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v_tag_2206_; 
lean_dec_ref(v_handler_2194_);
lean_dec(v_method_2193_);
v___x_2203_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__2));
v___x_2204_ = lean_string_append(v_errMsg_2201_, v___x_2203_);
v___x_2205_ = lean_mk_io_user_error(v___x_2204_);
v_tag_2206_ = 1;
struct lean_results_1 _res = {v___x_2205_, v_tag_2206_};
return _res;
}
else
{
lean_object* v___x_2207_; lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2207_ = l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures;
v___x_2208_ = lean_st_ref_get(v___x_2207_);
v___x_2209_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(v___x_2208_, v_method_2193_);
lean_dec(v___x_2208_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v_tag_2214_; 
lean_dec_ref(v_errMsg_2201_);
lean_inc(v_method_2193_);
v___x_2210_ = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1(v_method_2193_, v_handler_2194_);
v___x_2211_ = lean_st_ref_take(v___x_2207_);
v___x_2212_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2___redArg(v___x_2211_, v_method_2193_, v___x_2210_);
v___x_2213_ = lean_st_ref_put(v___x_2207_, v___x_2212_);
v_tag_2214_ = 0;
struct lean_results_1 _res = {v___x_2213_, v_tag_2214_};
return _res;
}
else
{
lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; uint8_t v_tag_2218_; 
lean_dec_ref(v_handler_2194_);
lean_dec(v_method_2193_);
v___x_2215_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__3));
v___x_2216_ = lean_string_append(v_errMsg_2201_, v___x_2215_);
v___x_2217_ = lean_mk_io_user_error(v___x_2216_);
v_tag_2218_ = 1;
struct lean_results_1 _res = {v___x_2217_, v_tag_2218_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___boxed(lean_object* v_method_2219_, lean_object* v_handler_2220_, lean_object* v_a_2221_){
_start:
{
lean_object* v_res_2222_; 
{
struct lean_results_1 _res = l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0(v_method_2219_, v_handler_2220_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2230_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_));
v___x_2231_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_));
return l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0(v___x_2230_, v___x_2231_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2____boxed(lean_object* v_a_2234_){
_start:
{
lean_object* v_res_2235_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2_();
v_res_2235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2235_, 0, _res.v0);
}
return v_res_2235_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b2_2236_, lean_object* v_x_2237_, lean_object* v_x_2238_){
_start:
{
uint8_t v___x_2239_; 
v___x_2239_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(v_x_2237_, v_x_2238_);
return v___x_2239_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b2_2240_, lean_object* v_x_2241_, lean_object* v_x_2242_){
_start:
{
uint8_t v_res_2243_; lean_object* v_r_2244_; 
v_res_2243_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b2_2240_, v_x_2241_, v_x_2242_);
lean_dec(v_x_2242_);
lean_dec_ref(v_x_2241_);
v_r_2244_ = lean_box(v_res_2243_);
return v_r_2244_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg(lean_object* v_x_2245_){
_start:
{
lean_inc_ref(v_x_2245_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_2245_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_2245_);
lean_dec_ref(v_x_2245_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_x_2246_){
_start:
{
lean_object* v_res_2247_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___redArg(v_x_2246_);
v_res_2247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2247_, 0, _res.v0);
}
lean_dec_ref(v_x_2246_);
return v_res_2247_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3(lean_object* v_00_u03b1_2248_, lean_object* v_x_2249_, lean_object* v___y_2250_){
_start:
{
lean_inc_ref(v_x_2249_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v_x_2249_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v_x_2249_);
lean_dec_ref(v_x_2249_);
return _res;
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_2251_, lean_object* v_x_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v_res_2254_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1_spec__3(v_00_u03b1_2251_, v_x_2252_, v___y_2253_);
v_res_2254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2254_, 0, _res.v0);
}
lean_dec_ref(v___y_2253_);
lean_dec_ref(v_x_2252_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2(lean_object* v_00_u03b2_2255_, lean_object* v_x_2256_, lean_object* v_x_2257_, lean_object* v_x_2258_){
_start:
{
lean_object* v___x_2259_; 
v___x_2259_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2___redArg(v_x_2256_, v_x_2257_, v_x_2258_);
return v___x_2259_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2260_, lean_object* v_x_2261_, size_t v_x_2262_, lean_object* v_x_2263_){
_start:
{
uint8_t v___x_2264_; 
v___x_2264_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___redArg(v_x_2261_, v_x_2262_, v_x_2263_);
return v___x_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2265_, lean_object* v_x_2266_, lean_object* v_x_2267_, lean_object* v_x_2268_){
_start:
{
size_t v_x_1437__boxed_2269_; uint8_t v_res_2270_; lean_object* v_r_2271_; 
v_x_1437__boxed_2269_ = lean_unbox_usize(v_x_2267_);
lean_dec(v_x_2267_);
v_res_2270_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1(v_00_u03b2_2265_, v_x_2266_, v_x_1437__boxed_2269_, v_x_2268_);
lean_dec(v_x_2268_);
lean_dec_ref(v_x_2266_);
v_r_2271_ = lean_box(v_res_2270_);
return v_r_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5(lean_object* v_00_u03b2_2272_, lean_object* v_x_2273_, size_t v_x_2274_, size_t v_x_2275_, lean_object* v_x_2276_, lean_object* v_x_2277_){
_start:
{
lean_object* v___x_2278_; 
v___x_2278_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___redArg(v_x_2273_, v_x_2274_, v_x_2275_, v_x_2276_, v_x_2277_);
return v___x_2278_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5___boxed(lean_object* v_00_u03b2_2279_, lean_object* v_x_2280_, lean_object* v_x_2281_, lean_object* v_x_2282_, lean_object* v_x_2283_, lean_object* v_x_2284_){
_start:
{
size_t v_x_1448__boxed_2285_; size_t v_x_1449__boxed_2286_; lean_object* v_res_2287_; 
v_x_1448__boxed_2285_ = lean_unbox_usize(v_x_2281_);
lean_dec(v_x_2281_);
v_x_1449__boxed_2286_ = lean_unbox_usize(v_x_2282_);
lean_dec(v_x_2282_);
v_res_2287_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5(v_00_u03b2_2279_, v_x_2280_, v_x_1448__boxed_2285_, v_x_1449__boxed_2286_, v_x_2283_, v_x_2284_);
return v_res_2287_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_2288_, lean_object* v_keys_2289_, lean_object* v_vals_2290_, lean_object* v_heq_2291_, lean_object* v_k_2292_, uint8_t v_miss_2293_, size_t v_i_2294_){
_start:
{
uint8_t v___x_2295_; 
v___x_2295_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___redArg(v_keys_2289_, v_k_2292_, v_miss_2293_, v_i_2294_);
return v___x_2295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2296_, lean_object* v_keys_2297_, lean_object* v_vals_2298_, lean_object* v_heq_2299_, lean_object* v_k_2300_, lean_object* v_miss_2301_, lean_object* v_i_2302_){
_start:
{
uint8_t v_miss_boxed_2303_; size_t v_i_boxed_2304_; uint8_t v_res_2305_; lean_object* v_r_2306_; 
v_miss_boxed_2303_ = lean_unbox(v_miss_2301_);
v_i_boxed_2304_ = lean_unbox_usize(v_i_2302_);
lean_dec(v_i_2302_);
v_res_2305_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0_spec__1_spec__2(v_00_u03b2_2296_, v_keys_2297_, v_vals_2298_, v_heq_2299_, v_k_2300_, v_miss_boxed_2303_, v_i_boxed_2304_);
lean_dec(v_k_2300_);
lean_dec_ref(v_vals_2298_);
lean_dec_ref(v_keys_2297_);
v_r_2306_ = lean_box(v_res_2305_);
return v_r_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7(lean_object* v_00_u03b2_2307_, lean_object* v_n_2308_, lean_object* v_k_2309_, lean_object* v_v_2310_){
_start:
{
lean_object* v___x_2311_; 
v___x_2311_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7___redArg(v_n_2308_, v_k_2309_, v_v_2310_);
return v___x_2311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_2312_, size_t v_depth_2313_, lean_object* v_keys_2314_, lean_object* v_vals_2315_, lean_object* v_heq_2316_, lean_object* v_i_2317_, lean_object* v_entries_2318_){
_start:
{
lean_object* v___x_2319_; 
v___x_2319_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___redArg(v_depth_2313_, v_keys_2314_, v_vals_2315_, v_i_2317_, v_entries_2318_);
return v___x_2319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8___boxed(lean_object* v_00_u03b2_2320_, lean_object* v_depth_2321_, lean_object* v_keys_2322_, lean_object* v_vals_2323_, lean_object* v_heq_2324_, lean_object* v_i_2325_, lean_object* v_entries_2326_){
_start:
{
size_t v_depth_boxed_2327_; lean_object* v_res_2328_; 
v_depth_boxed_2327_ = lean_unbox_usize(v_depth_2321_);
lean_dec(v_depth_2321_);
v_res_2328_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__8(v_00_u03b2_2320_, v_depth_boxed_2327_, v_keys_2322_, v_vals_2323_, v_heq_2324_, v_i_2325_, v_entries_2326_);
lean_dec_ref(v_vals_2323_);
lean_dec_ref(v_keys_2322_);
return v_res_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8(lean_object* v_00_u03b2_2329_, lean_object* v_x_2330_, lean_object* v_x_2331_, lean_object* v_x_2332_, lean_object* v_x_2333_){
_start:
{
lean_object* v___x_2334_; 
v___x_2334_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2_spec__5_spec__7_spec__8___redArg(v_x_2330_, v_x_2331_, v_x_2332_, v_x_2333_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorIdx___impl(lean_object* v_x_2335_){
_start:
{
lean_object* v___x_2336_; 
v___x_2336_ = lean_obj_tag_nat(v_x_2335_);
return v___x_2336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorIdx___impl___boxed(lean_object* v_x_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorIdx___impl(v_x_2337_);
lean_dec_ref(v_x_2337_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(lean_object* v_t_2339_, lean_object* v_k_2340_){
_start:
{
if (lean_ptr_tag(v_t_2339_) == 0)
{
lean_object* v_n_2341_; lean_object* v___x_2342_; 
v_n_2341_ = lean_ctor_get(v_t_2339_, 0);
lean_inc(v_n_2341_);
lean_dec_ref_known(v_t_2339_, 1);
v___x_2342_ = lean_apply_1(v_k_2340_, v_n_2341_);
return v___x_2342_;
}
else
{
lean_object* v_wi_2343_; lean_object* v___x_2344_; 
v_wi_2343_ = lean_ctor_get(v_t_2339_, 0);
lean_inc_ref(v_wi_2343_);
lean_dec_ref_known(v_t_2339_, 1);
v___x_2344_ = lean_apply_1(v_k_2340_, v_wi_2343_);
return v___x_2344_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim(lean_object* v_motive_2345_, lean_object* v_ctorIdx_2346_, lean_object* v_t_2347_, lean_object* v_h_2348_, lean_object* v_k_2349_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(v_t_2347_, v_k_2349_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___boxed(lean_object* v_motive_2351_, lean_object* v_ctorIdx_2352_, lean_object* v_t_2353_, lean_object* v_h_2354_, lean_object* v_k_2355_){
_start:
{
lean_object* v_res_2356_; 
v_res_2356_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim(v_motive_2351_, v_ctorIdx_2352_, v_t_2353_, v_h_2354_, v_k_2355_);
lean_dec(v_ctorIdx_2352_);
return v_res_2356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_global_elim___redArg(lean_object* v_t_2357_, lean_object* v_global_2358_){
_start:
{
lean_object* v___x_2359_; 
v___x_2359_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(v_t_2357_, v_global_2358_);
return v___x_2359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_global_elim(lean_object* v_motive_2360_, lean_object* v_t_2361_, lean_object* v_h_2362_, lean_object* v_global_2363_){
_start:
{
lean_object* v___x_2364_; 
v___x_2364_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(v_t_2361_, v_global_2363_);
return v___x_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_local_elim___redArg(lean_object* v_t_2365_, lean_object* v_local_2366_){
_start:
{
lean_object* v___x_2367_; 
v___x_2367_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(v_t_2365_, v_local_2366_);
return v___x_2367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_PanelWidgetsExtEntry_local_elim(lean_object* v_motive_2368_, lean_object* v_t_2369_, lean_object* v_h_2370_, lean_object* v_local_2371_){
_start:
{
lean_object* v___x_2372_; 
v___x_2372_ = l_Lean_Widget_PanelWidgetsExtEntry_ctorElim___redArg(v_t_2369_, v_local_2371_);
return v___x_2372_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg(lean_object* v_t_2373_, uint64_t v_k_2374_, lean_object* v_fallback_2375_){
_start:
{
if (!lean_is_scalar(v_t_2373_))
{
lean_object* v_k_2376_; lean_object* v_v_2377_; lean_object* v_l_2378_; lean_object* v_r_2379_; uint64_t v___x_2380_; uint8_t v___x_2381_; 
v_k_2376_ = lean_ctor_get(v_t_2373_, 1);
v_v_2377_ = lean_ctor_get(v_t_2373_, 2);
v_l_2378_ = lean_ctor_get(v_t_2373_, 3);
v_r_2379_ = lean_ctor_get(v_t_2373_, 4);
v___x_2380_ = lean_unbox_uint64(v_k_2376_);
v___x_2381_ = lean_uint64_dec_lt(v_k_2374_, v___x_2380_);
if (v___x_2381_ == 0)
{
uint64_t v___x_2382_; uint8_t v___x_2383_; 
v___x_2382_ = lean_unbox_uint64(v_k_2376_);
v___x_2383_ = lean_uint64_dec_eq(v_k_2374_, v___x_2382_);
if (v___x_2383_ == 0)
{
v_t_2373_ = v_r_2379_;
goto _start;
}
else
{
lean_inc(v_v_2377_);
return v_v_2377_;
}
}
else
{
v_t_2373_ = v_l_2378_;
goto _start;
}
}
else
{
lean_inc(v_fallback_2375_);
return v_fallback_2375_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_t_2386_, lean_object* v_k_2387_, lean_object* v_fallback_2388_){
_start:
{
uint64_t v_k_boxed_2389_; lean_object* v_res_2390_; 
v_k_boxed_2389_ = lean_unbox_uint64(v_k_2387_);
lean_dec_ref(v_k_2387_);
v_res_2390_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg(v_t_2386_, v_k_boxed_2389_, v_fallback_2388_);
lean_dec(v_fallback_2388_);
lean_dec(v_t_2386_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__0_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object* v_s_2391_, lean_object* v_x_2392_){
_start:
{
lean_object* v_fst_2393_; lean_object* v_snd_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2407_; 
v_fst_2393_ = lean_ctor_get(v_x_2392_, 0);
v_snd_2394_ = lean_ctor_get(v_x_2392_, 1);
v_isSharedCheck_2407_ = !lean_is_exclusive(v_x_2392_);
if (v_isSharedCheck_2407_ == 0)
{
v___x_2396_ = v_x_2392_;
v_isShared_2397_ = v_isSharedCheck_2407_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_snd_2394_);
lean_inc(v_fst_2393_);
lean_dec(v_x_2392_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2407_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
lean_object* v___x_2398_; lean_object* v___x_2399_; uint64_t v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2403_; 
v___x_2398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2398_, 0, v_snd_2394_);
v___x_2399_ = lean_box(0);
v___x_2400_ = lean_unbox_uint64(v_fst_2393_);
v___x_2401_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg(v_s_2391_, v___x_2400_, v___x_2399_);
if (v_isShared_2397_ == 0)
{
lean_ctor_set_tag(v___x_2396_, 1);
lean_ctor_set(v___x_2396_, 1, v___x_2401_);
lean_ctor_set(v___x_2396_, 0, v___x_2398_);
v___x_2403_ = v___x_2396_;
goto v_reusejp_2402_;
}
else
{
lean_object* v_reuseFailAlloc_2406_; 
v_reuseFailAlloc_2406_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2406_, 0, v___x_2398_);
lean_ctor_set(v_reuseFailAlloc_2406_, 1, v___x_2401_);
v___x_2403_ = v_reuseFailAlloc_2406_;
goto v_reusejp_2402_;
}
v_reusejp_2402_:
{
uint64_t v___x_2404_; lean_object* v___x_2405_; 
v___x_2404_ = lean_unbox_uint64(v_fst_2393_);
lean_dec(v_fst_2393_);
v___x_2405_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Widget_addBuiltinModule_spec__0___redArg(v___x_2404_, v___x_2403_, v_s_2391_);
return v___x_2405_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object* v_x_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v___x_2410_; lean_object* v___x_2411_; 
v___x_2410_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2410_, 0, v_a_2409_);
lean_inc_ref_n(v___x_2410_, 2);
v___x_2411_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2411_, 0, v___x_2410_);
lean_ctor_set(v___x_2411_, 1, v___x_2410_);
lean_ctor_set(v___x_2411_, 2, v___x_2410_);
return v___x_2411_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object* v_x_2412_, lean_object* v_a_2413_){
_start:
{
lean_object* v_res_2414_; 
v_res_2414_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__1_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(v_x_2412_, v_a_2413_);
lean_dec_ref(v_x_2412_);
return v_res_2414_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(lean_object* v___y_2415_){
_start:
{
lean_inc(v___y_2415_);
return v___y_2415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object* v___y_2416_){
_start:
{
lean_object* v_res_2417_; 
v_res_2417_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__2_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(v___y_2416_);
lean_dec(v___y_2416_);
return v_res_2417_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2434_; 
v___x_2434_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__5_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_));
return l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_2434_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_object* v_a_2437_){
_start:
{
lean_object* v_res_2438_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2_();
v_res_2438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2438_, 0, _res.v0);
}
return v_res_2438_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b4_2439_, lean_object* v_t_2440_, uint64_t v_k_2441_, lean_object* v_fallback_2442_){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___redArg(v_t_2440_, v_k_2441_, v_fallback_2442_);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b4_2444_, lean_object* v_t_2445_, lean_object* v_k_2446_, lean_object* v_fallback_2447_){
_start:
{
uint64_t v_k_boxed_2448_; lean_object* v_res_2449_; 
v_k_boxed_2448_ = lean_unbox_uint64(v_k_2446_);
lean_dec_ref(v_k_2446_);
v_res_2449_ = l_Std_DTreeMap_Internal_Impl_Const_getD___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2__spec__0(v_00_u03b4_2444_, v_t_2445_, v_k_boxed_2448_, v_fallback_2447_);
lean_dec(v_fallback_2447_);
lean_dec(v_t_2445_);
return v_res_2449_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg(lean_object* v_as_x27_2450_, lean_object* v_b_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
if (!lean_is_scalar(v_as_x27_2450_))
{
lean_object* v_head_2458_; 
v_head_2458_ = lean_ctor_get(v_as_x27_2450_, 0);
if (lean_obj_tag(v_head_2458_) == 0)
{
lean_object* v_tail_2459_; lean_object* v_n_2460_; lean_object* v___x_2461_; lean_object* v___x_2462_; lean_object* v___y_2463_; uint8_t v___y_2464_; 
v_tail_2459_ = lean_ctor_get(v_as_x27_2450_, 1);
v_n_2460_ = lean_ctor_get(v_head_2458_, 0);
v___x_2461_ = lean_box(0);
lean_inc(v_n_2460_);
v___x_2462_ = l_Lean_mkConst(v_n_2460_, v___x_2461_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalWidgetInstanceUnsafe(v___x_2462_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_);
v___y_2463_ = _res.v0;
v___y_2464_ = _res.v1;
}
if (v___y_2464_ == 0)
{
lean_object* v___x_2465_; 
v___x_2465_ = lean_array_push(v_b_2451_, v___y_2463_);
v_as_x27_2450_ = v_tail_2459_;
v_b_2451_ = v___x_2465_;
goto _start;
}
else
{
uint8_t v_tag_2468_; 
lean_dec_ref(v_b_2451_);
v_tag_2468_ = 1;
struct lean_results_1 _res = {v___y_2463_, v_tag_2468_};
return _res;
}
}
else
{
lean_object* v_tail_2469_; lean_object* v_wi_2470_; lean_object* v___x_2471_; 
v_tail_2469_ = lean_ctor_get(v_as_x27_2450_, 1);
v_wi_2470_ = lean_ctor_get(v_head_2458_, 0);
lean_inc_ref(v_wi_2470_);
v___x_2471_ = lean_array_push(v_b_2451_, v_wi_2470_);
v_as_x27_2450_ = v_tail_2469_;
v_b_2451_ = v___x_2471_;
goto _start;
}
}
else
{
uint8_t v_tag_2457_; 
v_tag_2457_ = 0;
struct lean_results_1 _res = {v_b_2451_, v_tag_2457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg___boxed(lean_object* v_as_x27_2474_, lean_object* v_b_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_){
_start:
{
lean_object* v_res_2481_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg(v_as_x27_2474_, v_b_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec(v_as_x27_2474_);
return v_res_2481_;
}
}
LEAN_EXPORT struct lean_results_1 l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1(lean_object* v_init_2482_, lean_object* v_x_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_){
_start:
{
if (!lean_is_scalar(v_x_2483_))
{
lean_object* v_v_2489_; lean_object* v_l_2490_; lean_object* v_r_2491_; lean_object* v___y_2492_; uint8_t v___y_2493_; 
v_v_2489_ = lean_ctor_get(v_x_2483_, 2);
v_l_2490_ = lean_ctor_get(v_x_2483_, 3);
v_r_2491_ = lean_ctor_get(v_x_2483_, 4);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1(v_init_2482_, v_l_2490_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_);
v___y_2492_ = _res.v0;
v___y_2493_ = _res.v1;
}
if (v___y_2493_ == 0)
{
lean_object* v_a_2494_; lean_object* v___y_2495_; uint8_t v___y_2496_; 
v_a_2494_ = lean_ctor_get(v___y_2492_, 0);
lean_inc(v_a_2494_);
lean_dec(v___y_2492_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg(v_v_2489_, v_a_2494_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_);
v___y_2495_ = _res.v0;
v___y_2496_ = _res.v1;
}
if (v___y_2496_ == 0)
{
v_init_2482_ = v___y_2495_;
v_x_2483_ = v_r_2491_;
goto _start;
}
else
{
uint8_t v_tag_2499_; 
v_tag_2499_ = 1;
struct lean_results_1 _res = {v___y_2495_, v_tag_2499_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2492_, v___y_2493_};
return _res;
}
}
else
{
lean_object* v___x_2500_; uint8_t v_tag_2501_; 
v___x_2500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2500_, 0, v_init_2482_);
v_tag_2501_ = 0;
struct lean_results_1 _res = {v___x_2500_, v_tag_2501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1___boxed(lean_object* v_init_2502_, lean_object* v_x_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_){
_start:
{
lean_object* v_res_2509_; 
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1(v_init_2502_, v_x_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_);
v_res_2509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2509_, 0, _res.v0);
}
lean_dec(v___y_2507_);
lean_dec_ref(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v_x_2503_);
return v_res_2509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_evalPanelWidgets(lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v_ret_2517_; lean_object* v___x_2518_; lean_object* v_env_2519_; lean_object* v___x_2520_; lean_object* v_ext_2521_; lean_object* v_toEnvExtension_2522_; lean_object* v_asyncMode_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; lean_object* v___x_2526_; lean_object* v___y_2527_; uint8_t v___y_2528_; 
v_ret_2517_ = ((lean_object*)(l_Lean_Widget_evalPanelWidgets___closed__0));
v___x_2518_ = lean_st_ref_get(v_a_2515_);
v_env_2519_ = lean_ctor_get(v___x_2518_, 0);
lean_inc_ref(v_env_2519_);
lean_dec(v___x_2518_);
v___x_2520_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v_ext_2521_ = lean_ctor_get(v___x_2520_, 1);
v_toEnvExtension_2522_ = lean_ctor_get(v_ext_2521_, 0);
v_asyncMode_2523_ = lean_ctor_get(v_toEnvExtension_2522_, 2);
v___x_2524_ = lean_box(1);
v___x_2525_ = 0;
v___x_2526_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2524_, v___x_2520_, v_env_2519_, v_asyncMode_2523_, v___x_2525_);
lean_dec_ref(v_env_2519_);
{
struct lean_results_1 _res = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Lean_Widget_evalPanelWidgets_spec__1(v_ret_2517_, v___x_2526_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2527_ = _res.v0;
v___y_2528_ = _res.v1;
}
lean_dec(v___x_2526_);
if (v___y_2528_ == 0)
{
lean_object* v_a_2529_; uint8_t v_tag_2530_; 
v_a_2529_ = lean_ctor_get(v___y_2527_, 0);
lean_inc(v_a_2529_);
lean_dec(v___y_2527_);
v_tag_2530_ = 0;
struct lean_results_1 _res = {v_a_2529_, v_tag_2530_};
return _res;
}
else
{
uint8_t v_tag_2531_; 
v_tag_2531_ = 1;
struct lean_results_1 _res = {v___y_2527_, v_tag_2531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_evalPanelWidgets___boxed(lean_object* v_a_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
lean_object* v_res_2537_; 
{
struct lean_results_1 _res = l_Lean_Widget_evalPanelWidgets(v_a_2532_, v_a_2533_, v_a_2534_, v_a_2535_);
v_res_2537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2537_, 0, _res.v0);
}
lean_dec(v_a_2535_);
lean_dec_ref(v_a_2534_);
lean_dec(v_a_2533_);
lean_dec_ref(v_a_2532_);
return v_res_2537_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0(lean_object* v_as_2538_, lean_object* v_as_x27_2539_, lean_object* v_b_2540_, lean_object* v_a_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___redArg(v_as_x27_2539_, v_b_2540_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0___boxed(lean_object* v_as_2549_, lean_object* v_as_x27_2550_, lean_object* v_b_2551_, lean_object* v_a_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
lean_object* v_res_2558_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Widget_evalPanelWidgets_spec__0(v_as_2549_, v_as_x27_2550_, v_b_2551_, v_a_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2558_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec(v_as_x27_2550_);
lean_dec(v_as_2549_);
return v_res_2558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___redArg(lean_object* v_inst_2559_, lean_object* v_inst_2560_, lean_object* v_inst_2561_, uint64_t v_h_2562_, lean_object* v_n_2563_){
_start:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; uint8_t v___x_2567_; lean_object* v___x_2568_; 
v___x_2564_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_2565_ = lean_box_uint64(v_h_2562_);
v___x_2566_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2566_, 0, v___x_2565_);
lean_ctor_set(v___x_2566_, 1, v_n_2563_);
v___x_2567_ = 0;
v___x_2568_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2559_, v_inst_2561_, v_inst_2560_, v___x_2564_, v___x_2566_, v___x_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___redArg___boxed(lean_object* v_inst_2569_, lean_object* v_inst_2570_, lean_object* v_inst_2571_, lean_object* v_h_2572_, lean_object* v_n_2573_){
_start:
{
uint64_t v_h_boxed_2574_; lean_object* v_res_2575_; 
v_h_boxed_2574_ = lean_unbox_uint64(v_h_2572_);
lean_dec_ref(v_h_2572_);
v_res_2575_ = l_Lean_Widget_addPanelWidgetGlobal___redArg(v_inst_2569_, v_inst_2570_, v_inst_2571_, v_h_boxed_2574_, v_n_2573_);
return v_res_2575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal(lean_object* v_m_2576_, lean_object* v_inst_2577_, lean_object* v_inst_2578_, lean_object* v_inst_2579_, uint64_t v_h_2580_, lean_object* v_n_2581_){
_start:
{
lean_object* v___x_2582_; 
v___x_2582_ = l_Lean_Widget_addPanelWidgetGlobal___redArg(v_inst_2577_, v_inst_2578_, v_inst_2579_, v_h_2580_, v_n_2581_);
return v___x_2582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetGlobal___boxed(lean_object* v_m_2583_, lean_object* v_inst_2584_, lean_object* v_inst_2585_, lean_object* v_inst_2586_, lean_object* v_h_2587_, lean_object* v_n_2588_){
_start:
{
uint64_t v_h_boxed_2589_; lean_object* v_res_2590_; 
v_h_boxed_2589_ = lean_unbox_uint64(v_h_2587_);
lean_dec_ref(v_h_2587_);
v_res_2590_ = l_Lean_Widget_addPanelWidgetGlobal(v_m_2583_, v_inst_2584_, v_inst_2585_, v_inst_2586_, v_h_boxed_2589_, v_n_2588_);
return v_res_2590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___redArg(lean_object* v_inst_2591_, lean_object* v_inst_2592_, lean_object* v_inst_2593_, uint64_t v_h_2594_, lean_object* v_n_2595_){
_start:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; uint8_t v___x_2599_; lean_object* v___x_2600_; 
v___x_2596_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_2597_ = lean_box_uint64(v_h_2594_);
v___x_2598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2598_, 0, v___x_2597_);
lean_ctor_set(v___x_2598_, 1, v_n_2595_);
v___x_2599_ = 2;
v___x_2600_ = l_Lean_ScopedEnvExtension_add___redArg(v_inst_2591_, v_inst_2593_, v_inst_2592_, v___x_2596_, v___x_2598_, v___x_2599_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___redArg___boxed(lean_object* v_inst_2601_, lean_object* v_inst_2602_, lean_object* v_inst_2603_, lean_object* v_h_2604_, lean_object* v_n_2605_){
_start:
{
uint64_t v_h_boxed_2606_; lean_object* v_res_2607_; 
v_h_boxed_2606_ = lean_unbox_uint64(v_h_2604_);
lean_dec_ref(v_h_2604_);
v_res_2607_ = l_Lean_Widget_addPanelWidgetScoped___redArg(v_inst_2601_, v_inst_2602_, v_inst_2603_, v_h_boxed_2606_, v_n_2605_);
return v_res_2607_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped(lean_object* v_m_2608_, lean_object* v_inst_2609_, lean_object* v_inst_2610_, lean_object* v_inst_2611_, uint64_t v_h_2612_, lean_object* v_n_2613_){
_start:
{
lean_object* v___x_2614_; 
v___x_2614_ = l_Lean_Widget_addPanelWidgetScoped___redArg(v_inst_2609_, v_inst_2610_, v_inst_2611_, v_h_2612_, v_n_2613_);
return v___x_2614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetScoped___boxed(lean_object* v_m_2615_, lean_object* v_inst_2616_, lean_object* v_inst_2617_, lean_object* v_inst_2618_, lean_object* v_h_2619_, lean_object* v_n_2620_){
_start:
{
uint64_t v_h_boxed_2621_; lean_object* v_res_2622_; 
v_h_boxed_2621_ = lean_unbox_uint64(v_h_2619_);
lean_dec_ref(v_h_2619_);
v_res_2622_ = l_Lean_Widget_addPanelWidgetScoped(v_m_2615_, v_inst_2616_, v_inst_2617_, v_inst_2618_, v_h_boxed_2621_, v_n_2620_);
return v_res_2622_;
}
}
LEAN_EXPORT uint8_t l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0(uint64_t v_x_2623_, uint64_t v_y_2624_){
_start:
{
uint8_t v___x_2625_; 
v___x_2625_ = lean_uint64_dec_lt(v_x_2623_, v_y_2624_);
if (v___x_2625_ == 0)
{
uint8_t v___x_2626_; 
v___x_2626_ = lean_uint64_dec_eq(v_x_2623_, v_y_2624_);
if (v___x_2626_ == 0)
{
uint8_t v___x_2627_; 
v___x_2627_ = 2;
return v___x_2627_;
}
else
{
uint8_t v___x_2628_; 
v___x_2628_ = 1;
return v___x_2628_;
}
}
else
{
uint8_t v___x_2629_; 
v___x_2629_ = 0;
return v___x_2629_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0___boxed(lean_object* v_x_2630_, lean_object* v_y_2631_){
_start:
{
uint64_t v_x_boxed_2632_; uint64_t v_y_boxed_2633_; uint8_t v_res_2634_; lean_object* v_r_2635_; 
v_x_boxed_2632_ = lean_unbox_uint64(v_x_2630_);
lean_dec_ref(v_x_2630_);
v_y_boxed_2633_ = lean_unbox_uint64(v_y_2631_);
lean_dec_ref(v_y_2631_);
v_res_2634_ = l_Lean_Widget_addPanelWidgetLocal___redArg___lam__0(v_x_boxed_2632_, v_y_boxed_2633_);
v_r_2635_ = lean_box(v_res_2634_);
return v_r_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__1(lean_object* v_wi_2636_, lean_object* v___f_2637_, lean_object* v_s_2638_){
_start:
{
uint64_t v_javascriptHash_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; 
v_javascriptHash_2639_ = lean_ctor_get_uint64(v_wi_2636_, sizeof(void*)*2);
v___x_2640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2640_, 0, v_wi_2636_);
v___x_2641_ = lean_box(0);
v___x_2642_ = lean_box_uint64(v_javascriptHash_2639_);
lean_inc(v_s_2638_);
lean_inc_ref(v___f_2637_);
v___x_2643_ = l_Std_DTreeMap_Internal_Impl_Const_getD___redArg(v___f_2637_, v_s_2638_, v___x_2642_, v___x_2641_);
v___x_2644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2640_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
v___x_2645_ = lean_box_uint64(v_javascriptHash_2639_);
v___x_2646_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_2637_, v___x_2645_, v___x_2644_, v_s_2638_);
return v___x_2646_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg___lam__2(lean_object* v___f_2647_, lean_object* v_env_2648_){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2649_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt;
v___x_2650_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v___x_2649_, v_env_2648_, v___f_2647_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___redArg(lean_object* v_inst_2652_, lean_object* v_wi_2653_){
_start:
{
lean_object* v_modifyEnv_2654_; lean_object* v___f_2655_; lean_object* v___f_2656_; lean_object* v___f_2657_; lean_object* v___x_2658_; 
v_modifyEnv_2654_ = lean_ctor_get(v_inst_2652_, 1);
lean_inc(v_modifyEnv_2654_);
lean_dec_ref(v_inst_2652_);
v___f_2655_ = ((lean_object*)(l_Lean_Widget_addPanelWidgetLocal___redArg___closed__0));
v___f_2656_ = lean_alloc_closure((void*)(l_Lean_Widget_addPanelWidgetLocal___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2656_, 0, v_wi_2653_);
lean_closure_set(v___f_2656_, 1, v___f_2655_);
v___f_2657_ = lean_alloc_closure((void*)(l_Lean_Widget_addPanelWidgetLocal___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2657_, 0, v___f_2656_);
v___x_2658_ = lean_apply_1(v_modifyEnv_2654_, v___f_2657_);
return v___x_2658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal(lean_object* v_m_2659_, lean_object* v_inst_2660_, lean_object* v_inst_2661_, lean_object* v_wi_2662_){
_start:
{
lean_object* v___x_2663_; 
v___x_2663_ = l_Lean_Widget_addPanelWidgetLocal___redArg(v_inst_2661_, v_wi_2662_);
return v___x_2663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_addPanelWidgetLocal___boxed(lean_object* v_m_2664_, lean_object* v_inst_2665_, lean_object* v_inst_2666_, lean_object* v_wi_2667_){
_start:
{
lean_object* v_res_2668_; 
v_res_2668_ = l_Lean_Widget_addPanelWidgetLocal(v_m_2664_, v_inst_2665_, v_inst_2666_, v_wi_2667_);
lean_dec_ref(v_inst_2665_);
return v_res_2668_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___lam__1(lean_object* v___f_2669_, uint64_t v_h_2670_, lean_object* v_st_2671_){
_start:
{
lean_object* v___x_2672_; lean_object* v___x_2673_; 
v___x_2672_ = lean_box_uint64(v_h_2670_);
v___x_2673_ = l_Std_DTreeMap_Internal_Impl_erase___redArg(v___f_2669_, v___x_2672_, v_st_2671_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___lam__1___boxed(lean_object* v___f_2674_, lean_object* v_h_2675_, lean_object* v_st_2676_){
_start:
{
uint64_t v_h_boxed_2677_; lean_object* v_res_2678_; 
v_h_boxed_2677_ = lean_unbox_uint64(v_h_2675_);
lean_dec_ref(v_h_2675_);
v_res_2678_ = l_Lean_Widget_erasePanelWidget___redArg___lam__1(v___f_2674_, v_h_boxed_2677_, v_st_2676_);
return v_res_2678_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg(lean_object* v_inst_2679_, uint64_t v_h_2680_){
_start:
{
lean_object* v_modifyEnv_2681_; lean_object* v___f_2682_; lean_object* v___x_2683_; lean_object* v___f_2684_; lean_object* v___f_2685_; lean_object* v___x_2686_; 
v_modifyEnv_2681_ = lean_ctor_get(v_inst_2679_, 1);
lean_inc(v_modifyEnv_2681_);
lean_dec_ref(v_inst_2679_);
v___f_2682_ = ((lean_object*)(l_Lean_Widget_addPanelWidgetLocal___redArg___closed__0));
v___x_2683_ = lean_box_uint64(v_h_2680_);
v___f_2684_ = lean_alloc_closure((void*)(l_Lean_Widget_erasePanelWidget___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2684_, 0, v___f_2682_);
lean_closure_set(v___f_2684_, 1, v___x_2683_);
v___f_2685_ = lean_alloc_closure((void*)(l_Lean_Widget_addPanelWidgetLocal___redArg___lam__2), 2, 1);
lean_closure_set(v___f_2685_, 0, v___f_2684_);
v___x_2686_ = lean_apply_1(v_modifyEnv_2681_, v___f_2685_);
return v___x_2686_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___redArg___boxed(lean_object* v_inst_2687_, lean_object* v_h_2688_){
_start:
{
uint64_t v_h_boxed_2689_; lean_object* v_res_2690_; 
v_h_boxed_2689_ = lean_unbox_uint64(v_h_2688_);
lean_dec_ref(v_h_2688_);
v_res_2690_ = l_Lean_Widget_erasePanelWidget___redArg(v_inst_2687_, v_h_boxed_2689_);
return v_res_2690_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget(lean_object* v_m_2691_, lean_object* v_inst_2692_, lean_object* v_inst_2693_, uint64_t v_h_2694_){
_start:
{
lean_object* v___x_2695_; 
v___x_2695_ = l_Lean_Widget_erasePanelWidget___redArg(v_inst_2693_, v_h_2694_);
return v___x_2695_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_erasePanelWidget___boxed(lean_object* v_m_2696_, lean_object* v_inst_2697_, lean_object* v_inst_2698_, lean_object* v_h_2699_){
_start:
{
uint64_t v_h_boxed_2700_; lean_object* v_res_2701_; 
v_h_boxed_2700_ = lean_unbox_uint64(v_h_2699_);
lean_dec_ref(v_h_2699_);
v_res_2701_ = l_Lean_Widget_erasePanelWidget(v_m_2696_, v_inst_2697_, v_inst_2698_, v_h_boxed_2700_);
lean_dec_ref(v_inst_2697_);
return v_res_2701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_WidgetInstance_ofHash(uint64_t v_hash_2702_, lean_object* v_props_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_){
_start:
{
lean_object* v___x_2707_; lean_object* v_env_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v_val_2712_; lean_object* v___x_2715_; 
v___x_2707_ = lean_st_ref_get(v_a_2705_);
v_env_2708_ = lean_ctor_get(v___x_2707_, 0);
lean_inc_ref(v_env_2708_);
lean_dec(v___x_2707_);
v___x_2709_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef;
v___x_2710_ = lean_st_ref_get(v___x_2709_);
v___x_2715_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_2710_, v_hash_2702_);
lean_dec(v___x_2710_);
if (!lean_is_scalar(v___x_2715_))
{
lean_object* v_val_2739_; lean_object* v_fst_2740_; 
lean_dec_ref(v_env_2708_);
v_val_2739_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2739_);
lean_dec_ref_known(v___x_2715_, 1);
v_fst_2740_ = lean_ctor_get(v_val_2739_, 0);
lean_inc(v_fst_2740_);
lean_dec(v_val_2739_);
v_val_2712_ = v_fst_2740_;
goto v___jp_2711_;
}
else
{
lean_object* v___x_2716_; lean_object* v_toEnvExtension_2717_; lean_object* v_asyncMode_2718_; lean_object* v___x_2719_; uint8_t v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v_state_2723_; lean_object* v_snd_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
v___x_2716_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry;
v_toEnvExtension_2717_ = lean_ctor_get(v___x_2716_, 0);
v_asyncMode_2718_ = lean_ctor_get(v_toEnvExtension_2717_, 2);
v___x_2719_ = lean_box(0);
v___x_2720_ = 0;
v___x_2721_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__3_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
v___x_2722_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2721_, v_toEnvExtension_2717_, v_env_2708_, v_asyncMode_2718_, v___x_2719_, v___x_2720_);
lean_dec_ref(v_env_2708_);
v_state_2723_ = lean_ctor_get(v___x_2722_, 1);
lean_inc(v_state_2723_);
lean_dec(v___x_2722_);
v_snd_2724_ = lean_ctor_get(v_state_2723_, 1);
lean_inc(v_snd_2724_);
lean_dec(v_state_2723_);
v___x_2725_ = lean_thunk_get_own(v_snd_2724_);
lean_dec(v_snd_2724_);
v___x_2726_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v___x_2725_, v_hash_2702_);
lean_dec(v___x_2725_);
if (!lean_is_scalar(v___x_2726_))
{
lean_object* v_val_2737_; lean_object* v_fst_2738_; 
v_val_2737_ = lean_ctor_get(v___x_2726_, 0);
lean_inc(v_val_2737_);
lean_dec_ref_known(v___x_2726_, 1);
v_fst_2738_ = lean_ctor_get(v_val_2737_, 0);
lean_inc(v_fst_2738_);
lean_dec(v_val_2737_);
v_val_2712_ = v_fst_2738_;
goto v___jp_2711_;
}
else
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; 
lean_dec_ref(v_props_2703_);
v___x_2727_ = ((lean_object*)(l_Lean_Widget_getWidgetSource___closed__0));
v___x_2728_ = lean_uint64_to_nat(v_hash_2702_);
v___x_2729_ = l_Nat_reprFast(v___x_2728_);
lean_dec(v___x_2728_);
v___x_2730_ = lean_string_append(v___x_2727_, v___x_2729_);
lean_dec_ref(v___x_2729_);
v___x_2731_ = ((lean_object*)(l_Lean_Widget_getWidgetSource___closed__1));
v___x_2732_ = lean_string_append(v___x_2730_, v___x_2731_);
v___x_2733_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2733_, 0, v___x_2732_);
v___x_2734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2734_, 0, v___x_2733_);
return l_Lean_throwError___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__0___redArg(v___x_2734_, v_a_2704_, v_a_2705_);
}
}
v___jp_2711_:
{
lean_object* v___x_2713_; uint8_t v_tag_2714_; 
v___x_2713_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_2713_, 0, v_val_2712_);
lean_ctor_set(v___x_2713_, 1, v_props_2703_);
lean_ctor_set_uint64(v___x_2713_, sizeof(void*)*2, v_hash_2702_);
v_tag_2714_ = 0;
struct lean_results_1 _res = {v___x_2713_, v_tag_2714_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_WidgetInstance_ofHash___boxed(lean_object* v_hash_2741_, lean_object* v_props_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
uint64_t v_hash_boxed_2746_; lean_object* v_res_2747_; 
v_hash_boxed_2746_ = lean_unbox_uint64(v_hash_2741_);
lean_dec_ref(v_hash_2741_);
{
struct lean_results_1 _res = l_Lean_Widget_WidgetInstance_ofHash(v_hash_boxed_2746_, v_props_2742_, v_a_2743_, v_a_2744_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
return v_res_2747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg(lean_object* v_t_2748_, lean_object* v___y_2749_){
_start:
{
lean_object* v___x_2751_; lean_object* v_infoState_2752_; uint8_t v_enabled_2753_; 
v___x_2751_ = lean_st_ref_get(v___y_2749_);
v_infoState_2752_ = lean_ctor_get(v___x_2751_, 8);
lean_inc_ref(v_infoState_2752_);
lean_dec(v___x_2751_);
v_enabled_2753_ = lean_ctor_get_uint8(v_infoState_2752_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2752_);
if (v_enabled_2753_ == 0)
{
lean_object* v___x_2754_; uint8_t v_tag_2755_; 
lean_dec_ref(v_t_2748_);
v___x_2754_ = lean_box(0);
v_tag_2755_ = 0;
struct lean_results_1 _res = {v___x_2754_, v_tag_2755_};
return _res;
}
else
{
lean_object* v___x_2756_; lean_object* v_infoState_2757_; lean_object* v_env_2758_; lean_object* v_nextMacroScope_2759_; lean_object* v_ngen_2760_; lean_object* v_auxDeclNGen_2761_; lean_object* v_traceState_2762_; lean_object* v_cache_2763_; lean_object* v_recordedDeps_2764_; lean_object* v_messages_2765_; lean_object* v_snapshotTasks_2766_; lean_object* v___x_2768_; uint8_t v_isShared_2769_; uint8_t v_isSharedCheck_2788_; 
v___x_2756_ = lean_st_ref_take(v___y_2749_);
v_infoState_2757_ = lean_ctor_get(v___x_2756_, 8);
v_env_2758_ = lean_ctor_get(v___x_2756_, 0);
v_nextMacroScope_2759_ = lean_ctor_get(v___x_2756_, 1);
v_ngen_2760_ = lean_ctor_get(v___x_2756_, 2);
v_auxDeclNGen_2761_ = lean_ctor_get(v___x_2756_, 3);
v_traceState_2762_ = lean_ctor_get(v___x_2756_, 4);
v_cache_2763_ = lean_ctor_get(v___x_2756_, 5);
v_recordedDeps_2764_ = lean_ctor_get(v___x_2756_, 6);
v_messages_2765_ = lean_ctor_get(v___x_2756_, 7);
v_snapshotTasks_2766_ = lean_ctor_get(v___x_2756_, 9);
v_isSharedCheck_2788_ = !lean_is_exclusive(v___x_2756_);
if (v_isSharedCheck_2788_ == 0)
{
v___x_2768_ = v___x_2756_;
v_isShared_2769_ = v_isSharedCheck_2788_;
goto v_resetjp_2767_;
}
else
{
lean_inc(v_snapshotTasks_2766_);
lean_inc(v_infoState_2757_);
lean_inc(v_messages_2765_);
lean_inc(v_recordedDeps_2764_);
lean_inc(v_cache_2763_);
lean_inc(v_traceState_2762_);
lean_inc(v_auxDeclNGen_2761_);
lean_inc(v_ngen_2760_);
lean_inc(v_nextMacroScope_2759_);
lean_inc(v_env_2758_);
lean_dec(v___x_2756_);
v___x_2768_ = lean_box(0);
v_isShared_2769_ = v_isSharedCheck_2788_;
goto v_resetjp_2767_;
}
v_resetjp_2767_:
{
uint8_t v_enabled_2770_; lean_object* v_assignment_2771_; lean_object* v_lazyAssignment_2772_; lean_object* v_trees_2773_; lean_object* v___x_2775_; uint8_t v_isShared_2776_; uint8_t v_isSharedCheck_2787_; 
v_enabled_2770_ = lean_ctor_get_uint8(v_infoState_2757_, sizeof(void*)*3);
v_assignment_2771_ = lean_ctor_get(v_infoState_2757_, 0);
v_lazyAssignment_2772_ = lean_ctor_get(v_infoState_2757_, 1);
v_trees_2773_ = lean_ctor_get(v_infoState_2757_, 2);
v_isSharedCheck_2787_ = !lean_is_exclusive(v_infoState_2757_);
if (v_isSharedCheck_2787_ == 0)
{
v___x_2775_ = v_infoState_2757_;
v_isShared_2776_ = v_isSharedCheck_2787_;
goto v_resetjp_2774_;
}
else
{
lean_inc(v_trees_2773_);
lean_inc(v_lazyAssignment_2772_);
lean_inc(v_assignment_2771_);
lean_dec(v_infoState_2757_);
v___x_2775_ = lean_box(0);
v_isShared_2776_ = v_isSharedCheck_2787_;
goto v_resetjp_2774_;
}
v_resetjp_2774_:
{
lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2780_; 
v___x_2777_ = lean_box(0);
v___x_2778_ = l_Lean_PersistentArray_push___redArg(v_trees_2773_, v_t_2748_);
if (v_isShared_2776_ == 0)
{
lean_ctor_set(v___x_2775_, 2, v___x_2778_);
v___x_2780_ = v___x_2775_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2786_; 
v_reuseFailAlloc_2786_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2786_, 0, v_assignment_2771_);
lean_ctor_set(v_reuseFailAlloc_2786_, 1, v_lazyAssignment_2772_);
lean_ctor_set(v_reuseFailAlloc_2786_, 2, v___x_2778_);
lean_ctor_set_uint8(v_reuseFailAlloc_2786_, sizeof(void*)*3, v_enabled_2770_);
v___x_2780_ = v_reuseFailAlloc_2786_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
lean_object* v___x_2782_; 
if (v_isShared_2769_ == 0)
{
lean_ctor_set(v___x_2768_, 8, v___x_2780_);
v___x_2782_ = v___x_2768_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_env_2758_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v_nextMacroScope_2759_);
lean_ctor_set(v_reuseFailAlloc_2785_, 2, v_ngen_2760_);
lean_ctor_set(v_reuseFailAlloc_2785_, 3, v_auxDeclNGen_2761_);
lean_ctor_set(v_reuseFailAlloc_2785_, 4, v_traceState_2762_);
lean_ctor_set(v_reuseFailAlloc_2785_, 5, v_cache_2763_);
lean_ctor_set(v_reuseFailAlloc_2785_, 6, v_recordedDeps_2764_);
lean_ctor_set(v_reuseFailAlloc_2785_, 7, v_messages_2765_);
lean_ctor_set(v_reuseFailAlloc_2785_, 8, v___x_2780_);
lean_ctor_set(v_reuseFailAlloc_2785_, 9, v_snapshotTasks_2766_);
v___x_2782_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2783_; uint8_t v_tag_2784_; 
v___x_2783_ = lean_st_ref_put(v___y_2749_, v___x_2782_);
v_tag_2784_ = 0;
struct lean_results_1 _res = {v___x_2777_, v_tag_2784_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg___boxed(lean_object* v_t_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
lean_object* v_res_2792_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg(v_t_2789_, v___y_2790_);
v_res_2792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2792_, 0, _res.v0);
}
lean_dec(v___y_2790_);
return v_res_2792_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2793_ = lean_unsigned_to_nat(32u);
v___x_2794_ = lean_mk_empty_array_with_capacity(v___x_2793_);
v___x_2795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2795_, 0, v___x_2794_);
return v___x_2795_;
}
}
static lean_object* _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1(void){
_start:
{
size_t v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; 
v___x_2796_ = ((size_t)5ULL);
v___x_2797_ = lean_unsigned_to_nat(0u);
v___x_2798_ = lean_unsigned_to_nat(32u);
v___x_2799_ = lean_mk_empty_array_with_capacity(v___x_2798_);
v___x_2800_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__0);
v___x_2801_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2801_, 0, v___x_2800_);
lean_ctor_set(v___x_2801_, 1, v___x_2799_);
lean_ctor_set(v___x_2801_, 2, v___x_2797_);
lean_ctor_set(v___x_2801_, 3, v___x_2797_);
lean_ctor_set_usize(v___x_2801_, 4, v___x_2796_);
return v___x_2801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0(lean_object* v_t_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v___x_2806_; lean_object* v_infoState_2807_; uint8_t v_enabled_2808_; 
v___x_2806_ = lean_st_ref_get(v___y_2804_);
v_infoState_2807_ = lean_ctor_get(v___x_2806_, 8);
lean_inc_ref(v_infoState_2807_);
lean_dec(v___x_2806_);
v_enabled_2808_ = lean_ctor_get_uint8(v_infoState_2807_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2807_);
if (v_enabled_2808_ == 0)
{
lean_object* v___x_2809_; uint8_t v_tag_2810_; 
lean_dec_ref(v_t_2802_);
v___x_2809_ = lean_box(0);
v_tag_2810_ = 0;
struct lean_results_1 _res = {v___x_2809_, v_tag_2810_};
return _res;
}
else
{
lean_object* v___x_2811_; lean_object* v___x_2812_; 
v___x_2811_ = lean_obj_once(&l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1, &l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1_once, _init_l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___closed__1);
v___x_2812_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2812_, 0, v_t_2802_);
lean_ctor_set(v___x_2812_, 1, v___x_2811_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg(v___x_2812_, v___y_2804_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0___boxed(lean_object* v_t_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_){
_start:
{
lean_object* v_res_2819_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0(v_t_2815_, v___y_2816_, v___y_2817_);
v_res_2819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2819_, 0, _res.v0);
}
lean_dec(v___y_2817_);
lean_dec_ref(v___y_2816_);
return v_res_2819_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_savePanelWidgetInfo(uint64_t v_hash_2820_, lean_object* v_props_2821_, lean_object* v_stx_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_){
_start:
{
lean_object* v___y_2826_; uint8_t v___y_2827_; 
{
struct lean_results_1 _res = l_Lean_Widget_WidgetInstance_ofHash(v_hash_2820_, v_props_2821_, v_a_2823_, v_a_2824_);
v___y_2826_ = _res.v0;
v___y_2827_ = _res.v1;
}
if (v___y_2827_ == 0)
{
lean_object* v___x_2828_; lean_object* v___x_2829_; 
v___x_2828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2828_, 0, v___y_2826_);
lean_ctor_set(v___x_2828_, 1, v_stx_2822_);
v___x_2829_ = lean_alloc_ctor(9, 1, 0);
lean_ctor_set(v___x_2829_, 0, v___x_2828_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0(v___x_2829_, v_a_2823_, v_a_2824_);
}
else
{
uint8_t v_tag_2832_; 
lean_dec(v_stx_2822_);
v_tag_2832_ = 1;
struct lean_results_1 _res = {v___y_2826_, v_tag_2832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_savePanelWidgetInfo___boxed(lean_object* v_hash_2833_, lean_object* v_props_2834_, lean_object* v_stx_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_, lean_object* v_a_2838_){
_start:
{
uint64_t v_hash_boxed_2839_; lean_object* v_res_2840_; 
v_hash_boxed_2839_ = lean_unbox_uint64(v_hash_2833_);
lean_dec_ref(v_hash_2833_);
{
struct lean_results_1 _res = l_Lean_Widget_savePanelWidgetInfo(v_hash_boxed_2839_, v_props_2834_, v_stx_2835_, v_a_2836_, v_a_2837_);
v_res_2840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2840_, 0, _res.v0);
}
lean_dec(v_a_2837_);
lean_dec_ref(v_a_2836_);
return v_res_2840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0(lean_object* v_t_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___redArg(v_t_2841_, v___y_2843_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0___boxed(lean_object* v_t_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
lean_object* v_res_2851_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Widget_savePanelWidgetInfo_spec__0_spec__0(v_t_2847_, v___y_2848_, v___y_2849_);
v_res_2851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2851_, 0, _res.v0);
}
lean_dec(v___y_2849_);
lean_dec_ref(v___y_2848_);
return v_res_2851_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonUserWidgetDefinition_toJson(lean_object* v_x_2858_){
_start:
{
lean_object* v_name_2859_; lean_object* v_javascript_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2880_; 
v_name_2859_ = lean_ctor_get(v_x_2858_, 0);
v_javascript_2860_ = lean_ctor_get(v_x_2858_, 1);
v_isSharedCheck_2880_ = !lean_is_exclusive(v_x_2858_);
if (v_isSharedCheck_2880_ == 0)
{
v___x_2862_ = v_x_2858_;
v_isShared_2863_ = v_isSharedCheck_2880_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_javascript_2860_);
lean_inc(v_name_2859_);
lean_dec(v_x_2858_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2880_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v___x_2864_; lean_object* v___x_2865_; lean_object* v___x_2867_; 
v___x_2864_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0));
v___x_2865_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2865_, 0, v_name_2859_);
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 1, v___x_2865_);
lean_ctor_set(v___x_2862_, 0, v___x_2864_);
v___x_2867_ = v___x_2862_;
goto v_reusejp_2866_;
}
else
{
lean_object* v_reuseFailAlloc_2879_; 
v_reuseFailAlloc_2879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2879_, 0, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2879_, 1, v___x_2865_);
v___x_2867_ = v_reuseFailAlloc_2879_;
goto v_reusejp_2866_;
}
v_reusejp_2866_:
{
lean_object* v___x_2868_; lean_object* v___x_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2868_ = lean_box(0);
v___x_2869_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2869_, 0, v___x_2867_);
lean_ctor_set(v___x_2869_, 1, v___x_2868_);
v___x_2870_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1));
v___x_2871_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2871_, 0, v_javascript_2860_);
v___x_2872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2872_, 0, v___x_2870_);
lean_ctor_set(v___x_2872_, 1, v___x_2871_);
v___x_2873_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2873_, 0, v___x_2872_);
lean_ctor_set(v___x_2873_, 1, v___x_2868_);
v___x_2874_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2874_, 0, v___x_2873_);
lean_ctor_set(v___x_2874_, 1, v___x_2868_);
v___x_2875_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2875_, 0, v___x_2869_);
lean_ctor_set(v___x_2875_, 1, v___x_2874_);
v___x_2876_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2));
v___x_2877_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(v___x_2875_, v___x_2876_);
v___x_2878_ = l_Lean_Json_mkObj(v___x_2877_);
lean_dec(v___x_2877_);
return v___x_2878_;
}
}
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2(void){
_start:
{
uint8_t v___x_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
v___x_2888_ = 1;
v___x_2889_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1));
v___x_2890_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2889_, v___x_2888_);
return v___x_2890_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3(void){
_start:
{
lean_object* v___x_2891_; lean_object* v___x_2892_; lean_object* v___x_2893_; 
v___x_2891_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__3___closed__6_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_));
v___x_2892_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__2);
v___x_2893_ = lean_string_append(v___x_2892_, v___x_2891_);
return v___x_2893_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5(void){
_start:
{
uint8_t v___x_2896_; lean_object* v___x_2897_; lean_object* v___x_2898_; 
v___x_2896_ = 1;
v___x_2897_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__4));
v___x_2898_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2897_, v___x_2896_);
return v___x_2898_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6(void){
_start:
{
lean_object* v___x_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; 
v___x_2899_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__5);
v___x_2900_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3);
v___x_2901_ = lean_string_append(v___x_2900_, v___x_2899_);
return v___x_2901_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7(void){
_start:
{
lean_object* v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2902_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7));
v___x_2903_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__6);
v___x_2904_ = lean_string_append(v___x_2903_, v___x_2902_);
return v___x_2904_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9(void){
_start:
{
uint8_t v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; 
v___x_2907_ = 1;
v___x_2908_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__8));
v___x_2909_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2908_, v___x_2907_);
return v___x_2909_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10(void){
_start:
{
lean_object* v___x_2910_; lean_object* v___x_2911_; lean_object* v___x_2912_; 
v___x_2910_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__9);
v___x_2911_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__3);
v___x_2912_ = lean_string_append(v___x_2911_, v___x_2910_);
return v___x_2912_;
}
}
static lean_object* _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11(void){
_start:
{
lean_object* v___x_2913_; lean_object* v___x_2914_; lean_object* v___x_2915_; 
v___x_2913_ = ((lean_object*)(l_Lean_Widget_instFromJsonGetWidgetSourceParams_fromJson___closed__7));
v___x_2914_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__10);
v___x_2915_ = lean_string_append(v___x_2914_, v___x_2913_);
return v___x_2915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson(lean_object* v_json_2916_){
_start:
{
lean_object* v___x_2917_; lean_object* v___y_2918_; uint8_t v___y_2919_; 
v___x_2917_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(v_json_2916_, v___x_2917_);
v___y_2918_ = _res.v0;
v___y_2919_ = _res.v1;
}
if (v___y_2919_ == 0)
{
lean_object* v___x_2920_; lean_object* v___x_2921_; uint8_t v_tag_2922_; 
v___x_2920_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__7);
v___x_2921_ = lean_string_append(v___x_2920_, v___y_2918_);
lean_dec(v___y_2918_);
v_tag_2922_ = 0;
struct lean_results_1 _res = {v___x_2921_, v_tag_2922_};
return _res;
}
else
{
lean_object* v___x_2923_; lean_object* v___y_2924_; uint8_t v___y_2925_; 
v___x_2923_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonWidgetSource_fromJson_spec__0(v_json_2916_, v___x_2923_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
lean_object* v___x_2926_; lean_object* v___x_2927_; uint8_t v_tag_2928_; 
lean_dec(v___y_2918_);
v___x_2926_ = lean_obj_once(&l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11, &l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11_once, _init_l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__11);
v___x_2927_ = lean_string_append(v___x_2926_, v___y_2924_);
lean_dec(v___y_2924_);
v_tag_2928_ = 0;
struct lean_results_1 _res = {v___x_2927_, v_tag_2928_};
return _res;
}
else
{
lean_object* v___x_2929_; uint8_t v_tag_2930_; 
v___x_2929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___y_2918_);
lean_ctor_set(v___x_2929_, 1, v___y_2924_);
v_tag_2930_ = 1;
struct lean_results_1 _res = {v___x_2929_, v_tag_2930_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___boxed(lean_object* v_json_2931_){
_start:
{
lean_object* v_res_2932_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson(v_json_2931_);
v_res_2932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2932_, 0, _res.v0);
}
lean_dec(v_json_2931_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0(lean_object* v_uwd_2935_){
_start:
{
lean_object* v_javascript_2936_; uint64_t v___x_2937_; lean_object* v___x_2938_; 
v_javascript_2936_ = lean_ctor_get(v_uwd_2935_, 1);
v___x_2937_ = lean_string_hash(v_javascript_2936_);
lean_inc_ref(v_javascript_2936_);
v___x_2938_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_2938_, 0, v_javascript_2936_);
lean_ctor_set_uint64(v___x_2938_, sizeof(void*)*1, v___x_2937_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0___boxed(lean_object* v_uwd_2939_){
_start:
{
lean_object* v_res_2940_; 
v_res_2940_ = l_Lean_Widget_instToModuleUserWidgetDefinition___lam__0(v_uwd_2939_);
lean_dec_ref(v_uwd_2939_);
return v_res_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0(lean_object* v_____do__lift_2943_, lean_object* v_id_2944_, lean_object* v_inst_2945_, lean_object* v_inst_2946_, lean_object* v___x_2947_, lean_object* v_____do__lift_2948_){
_start:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; 
v___x_2949_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_____do__lift_2943_, v_____do__lift_2948_, v___x_2949_, v_id_2944_);
v___x_2950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2950_, 0, _res.v0);
}
v___x_2951_ = l_Lean_ofExcept___redArg(v_inst_2945_, v_inst_2946_, v___x_2947_, v___x_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0___boxed(lean_object* v_____do__lift_2952_, lean_object* v_id_2953_, lean_object* v_inst_2954_, lean_object* v_inst_2955_, lean_object* v___x_2956_, lean_object* v_____do__lift_2957_){
_start:
{
lean_object* v_res_2958_; 
v_res_2958_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0(v_____do__lift_2952_, v_id_2953_, v_inst_2954_, v_inst_2955_, v___x_2956_, v_____do__lift_2957_);
lean_dec_ref(v_____do__lift_2957_);
lean_dec_ref(v_____do__lift_2952_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__1(lean_object* v_inst_2959_, lean_object* v_id_2960_, lean_object* v_inst_2961_, lean_object* v_inst_2962_, lean_object* v___x_2963_, lean_object* v_toBind_2964_, lean_object* v_____do__lift_2965_){
_start:
{
lean_object* v_getOptions_2966_; lean_object* v___f_2967_; lean_object* v___x_2968_; 
v_getOptions_2966_ = lean_ctor_get(v_inst_2959_, 0);
lean_inc(v_getOptions_2966_);
lean_dec_ref(v_inst_2959_);
v___f_2967_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2967_, 0, v_____do__lift_2965_);
lean_closure_set(v___f_2967_, 1, v_id_2960_);
lean_closure_set(v___f_2967_, 2, v_inst_2961_);
lean_closure_set(v___f_2967_, 3, v_inst_2962_);
lean_closure_set(v___f_2967_, 4, v___x_2963_);
v___x_2968_ = lean_apply_4(v_toBind_2964_, lean_box(0), lean_box(0), v_getOptions_2966_, v___f_2967_);
return v___x_2968_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg(lean_object* v_inst_2970_, lean_object* v_inst_2971_, lean_object* v_inst_2972_, lean_object* v_inst_2973_, lean_object* v_id_2974_){
_start:
{
lean_object* v_toBind_2975_; lean_object* v_getEnv_2976_; lean_object* v___x_2977_; lean_object* v___f_2978_; lean_object* v___x_2979_; 
v_toBind_2975_ = lean_ctor_get(v_inst_2970_, 1);
lean_inc_n(v_toBind_2975_, 2);
v_getEnv_2976_ = lean_ctor_get(v_inst_2971_, 0);
lean_inc(v_getEnv_2976_);
lean_dec_ref(v_inst_2971_);
v___x_2977_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___closed__0));
v___f_2978_ = lean_alloc_closure((void*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2978_, 0, v_inst_2972_);
lean_closure_set(v___f_2978_, 1, v_id_2974_);
lean_closure_set(v___f_2978_, 2, v_inst_2970_);
lean_closure_set(v___f_2978_, 3, v_inst_2973_);
lean_closure_set(v___f_2978_, 4, v___x_2977_);
lean_closure_set(v___f_2978_, 5, v_toBind_2975_);
v___x_2979_ = lean_apply_4(v_toBind_2975_, lean_box(0), lean_box(0), v_getEnv_2976_, v___f_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe(lean_object* v_m_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_id_2985_){
_start:
{
lean_object* v___x_2986_; 
v___x_2986_ = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___redArg(v_inst_2981_, v_inst_2982_, v_inst_2983_, v_inst_2984_, v_id_2985_);
return v___x_2986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f___lam__0(lean_object* v_text_2987_, lean_object* v_hoverLine_2988_, lean_object* v_x_2989_, lean_object* v_x_2990_, lean_object* v_x_2991_){
_start:
{
if (lean_ptr_tag(v_x_2990_) == 9)
{
lean_object* v_i_2992_; lean_object* v___x_2993_; 
v_i_2992_ = lean_ctor_get(v_x_2990_, 0);
v___x_2993_ = l_Lean_Elab_Info_pos_x3f(v_x_2990_);
if (lean_obj_tag(v___x_2993_) == 1)
{
lean_object* v_val_2994_; lean_object* v___x_2995_; 
v_val_2994_ = lean_ctor_get(v___x_2993_, 0);
lean_inc(v_val_2994_);
lean_dec_ref_known(v___x_2993_, 1);
v___x_2995_ = l_Lean_Elab_Info_tailPos_x3f(v_x_2990_);
if (lean_obj_tag(v___x_2995_) == 1)
{
lean_object* v_val_2996_; lean_object* v___x_2998_; uint8_t v_isShared_2999_; uint8_t v_isSharedCheck_3011_; 
v_val_2996_ = lean_ctor_get(v___x_2995_, 0);
v_isSharedCheck_3011_ = !lean_is_exclusive(v___x_2995_);
if (v_isSharedCheck_3011_ == 0)
{
v___x_2998_ = v___x_2995_;
v_isShared_2999_ = v_isSharedCheck_3011_;
goto v_resetjp_2997_;
}
else
{
lean_inc(v_val_2996_);
lean_dec(v___x_2995_);
v___x_2998_ = lean_box(0);
v_isShared_2999_ = v_isSharedCheck_3011_;
goto v_resetjp_2997_;
}
v_resetjp_2997_:
{
lean_object* v___x_3000_; lean_object* v_line_3001_; uint8_t v___x_3002_; 
lean_inc_ref(v_text_2987_);
v___x_3000_ = l_Lean_FileMap_utf8PosToLspPos(v_text_2987_, v_val_2994_);
lean_dec(v_val_2994_);
v_line_3001_ = lean_ctor_get(v___x_3000_, 0);
lean_inc(v_line_3001_);
lean_dec_ref(v___x_3000_);
v___x_3002_ = lean_nat_dec_le(v_line_3001_, v_hoverLine_2988_);
lean_dec(v_line_3001_);
if (v___x_3002_ == 0)
{
lean_object* v___x_3003_; 
lean_del_object(v___x_2998_);
lean_dec(v_val_2996_);
lean_dec_ref(v_text_2987_);
v___x_3003_ = lean_box(0);
return v___x_3003_;
}
else
{
lean_object* v___x_3004_; lean_object* v_line_3005_; uint8_t v___x_3006_; 
v___x_3004_ = l_Lean_FileMap_utf8PosToLspPos(v_text_2987_, v_val_2996_);
lean_dec(v_val_2996_);
v_line_3005_ = lean_ctor_get(v___x_3004_, 0);
lean_inc(v_line_3005_);
lean_dec_ref(v___x_3004_);
v___x_3006_ = lean_nat_dec_le(v_hoverLine_2988_, v_line_3005_);
lean_dec(v_line_3005_);
if (v___x_3006_ == 0)
{
lean_object* v___x_3007_; 
lean_del_object(v___x_2998_);
v___x_3007_ = lean_box(0);
return v___x_3007_;
}
else
{
lean_object* v___x_3009_; 
lean_inc_ref(v_i_2992_);
if (v_isShared_2999_ == 0)
{
lean_ctor_set(v___x_2998_, 0, v_i_2992_);
v___x_3009_ = v___x_2998_;
goto v_reusejp_3008_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v_i_2992_);
v___x_3009_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3008_;
}
v_reusejp_3008_:
{
return v___x_3009_;
}
}
}
}
}
else
{
lean_object* v___x_3012_; 
lean_dec(v___x_2995_);
lean_dec(v_val_2994_);
lean_dec_ref(v_text_2987_);
v___x_3012_ = lean_box(0);
return v___x_3012_;
}
}
else
{
lean_object* v___x_3013_; 
lean_dec(v___x_2993_);
lean_dec_ref(v_text_2987_);
v___x_3013_ = lean_box(0);
return v___x_3013_;
}
}
else
{
lean_object* v___x_3014_; 
lean_dec_ref(v_text_2987_);
v___x_3014_ = lean_box(0);
return v___x_3014_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f___lam__0___boxed(lean_object* v_text_3015_, lean_object* v_hoverLine_3016_, lean_object* v_x_3017_, lean_object* v_x_3018_, lean_object* v_x_3019_){
_start:
{
lean_object* v_res_3020_; 
v_res_3020_ = l_Lean_Widget_widgetInfosAt_x3f___lam__0(v_text_3015_, v_hoverLine_3016_, v_x_3017_, v_x_3018_, v_x_3019_);
lean_dec_ref(v_x_3019_);
lean_dec_ref(v_x_3018_);
lean_dec_ref(v_x_3017_);
lean_dec(v_hoverLine_3016_);
return v_res_3020_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_widgetInfosAt_x3f(lean_object* v_text_3021_, lean_object* v_t_3022_, lean_object* v_hoverLine_3023_){
_start:
{
lean_object* v___f_3024_; lean_object* v___x_3025_; 
v___f_3024_ = lean_alloc_closure((void*)(l_Lean_Widget_widgetInfosAt_x3f___lam__0___boxed), 5, 2);
lean_closure_set(v___f_3024_, 0, v_text_3021_);
lean_closure_set(v___f_3024_, 1, v_hoverLine_3023_);
v___x_3025_ = l_Lean_Elab_InfoTree_deepestNodes___redArg(v___f_3024_, v_t_3022_);
return v___x_3025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(lean_object* v_j_3026_, lean_object* v_k_3027_){
_start:
{
lean_object* v___x_3028_; uint8_t v_tag_3029_; 
v___x_3028_ = l_Lean_Json_getObjValD(v_j_3026_, v_k_3027_);
v_tag_3029_ = 1;
struct lean_results_1 _res = {v___x_3028_, v_tag_3029_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0___boxed(lean_object* v_j_3030_, lean_object* v_k_3031_){
_start:
{
lean_object* v_res_3032_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(v_j_3030_, v_k_3031_);
v_res_3032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3032_, 0, _res.v0);
}
lean_dec_ref(v_k_3031_);
lean_dec(v_j_3030_);
return v_res_3032_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1(lean_object* v_x_3035_){
_start:
{
if (lean_obj_tag(v_x_3035_) == 0)
{
lean_object* v___x_3036_; 
v___x_3036_ = ((lean_object*)(l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___closed__0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3036_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3036_);
lean_dec_ref(v___x_3036_);
return _res;
}
else
{
lean_object* v___x_3037_; uint8_t v_tag_3038_; 
v___x_3037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3037_, 0, v_x_3035_);
v_tag_3038_ = 1;
struct lean_results_1 _res = {v___x_3037_, v_tag_3038_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1___boxed(lean_object* v_x_3039_){
_start:
{
lean_object* v_res_3040_; 
{
struct lean_results_1 _res = l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1(v_x_3039_);
v_res_3040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3040_, 0, _res.v0);
}
return v_res_3040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1(lean_object* v_j_3041_, lean_object* v_k_3042_){
_start:
{
lean_object* v___x_3043_; 
v___x_3043_ = l_Lean_Json_getObjValD(v_j_3041_, v_k_3042_);
return l_Lean_Option_fromJson_x3f___at___00Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1_spec__1(v___x_3043_);
}
}
LEAN_EXPORT lean_object* l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1___boxed(lean_object* v_j_3046_, lean_object* v_k_3047_){
_start:
{
lean_object* v_res_3048_; 
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1(v_j_3046_, v_k_3047_);
v_res_3048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3048_, 0, _res.v0);
}
lean_dec_ref(v_k_3047_);
lean_dec(v_j_3046_);
return v_res_3048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_(lean_object* v_json_3053_){
_start:
{
lean_object* v___x_3054_; lean_object* v___y_3055_; uint8_t v___y_3056_; lean_object* v___x_3057_; lean_object* v___y_3058_; uint8_t v___y_3059_; lean_object* v___x_3060_; lean_object* v___y_3061_; uint8_t v___y_3062_; lean_object* v___x_3063_; lean_object* v___y_3064_; uint8_t v___y_3065_; lean_object* v___x_3066_; lean_object* v___y_3067_; uint8_t v___y_3068_; lean_object* v___x_3069_; uint8_t v_tag_3070_; 
v___x_3054_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(v_json_3053_, v___x_3054_);
v___y_3055_ = _res.v0;
v___y_3056_ = _res.v1;
}
v___x_3057_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(v_json_3053_, v___x_3057_);
v___y_3058_ = _res.v0;
v___y_3059_ = _res.v1;
}
v___x_3060_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(v_json_3053_, v___x_3060_);
v___y_3061_ = _res.v0;
v___y_3062_ = _res.v1;
}
v___x_3063_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1(v_json_3053_, v___x_3063_);
v___y_3064_ = _res.v0;
v___y_3065_ = _res.v1;
}
v___x_3066_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__1(v_json_3053_, v___x_3066_);
v___y_3067_ = _res.v0;
v___y_3068_ = _res.v1;
}
v___x_3069_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3069_, 0, v___y_3055_);
lean_ctor_set(v___x_3069_, 1, v___y_3058_);
lean_ctor_set(v___x_3069_, 2, v___y_3061_);
lean_ctor_set(v___x_3069_, 3, v___y_3064_);
lean_ctor_set(v___x_3069_, 4, v___y_3067_);
v_tag_3070_ = 1;
struct lean_results_1 _res = {v___x_3069_, v_tag_3070_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16____boxed(lean_object* v_json_3071_){
_start:
{
lean_object* v_res_3072_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_(v_json_3071_);
v_res_3072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3072_, 0, _res.v0);
}
lean_dec(v_json_3071_);
return v_res_3072_;
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0(lean_object* v_k_3075_, lean_object* v_x_3076_){
_start:
{
if (!lean_is_scalar(v_x_3076_))
{
lean_object* v_val_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; lean_object* v___x_3081_; 
v_val_3078_ = lean_ctor_get(v_x_3076_, 0);
lean_inc(v_val_3078_);
v___x_3079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3079_, 0, v_k_3075_);
lean_ctor_set(v___x_3079_, 1, v_val_3078_);
v___x_3080_ = lean_box(0);
v___x_3081_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3081_, 0, v___x_3079_);
lean_ctor_set(v___x_3081_, 1, v___x_3080_);
return v___x_3081_;
}
else
{
lean_object* v___x_3077_; 
lean_dec_ref(v_k_3075_);
v___x_3077_ = lean_box(0);
return v___x_3077_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0___boxed(lean_object* v_k_3082_, lean_object* v_x_3083_){
_start:
{
lean_object* v_res_3084_; 
v_res_3084_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0(v_k_3082_, v_x_3083_);
lean_dec(v_x_3083_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38_(lean_object* v_x_3085_){
_start:
{
lean_object* v_id_3086_; lean_object* v_javascriptHash_3087_; lean_object* v_props_3088_; lean_object* v_range_x3f_3089_; lean_object* v_name_x3f_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___x_3111_; lean_object* v___x_3112_; 
v_id_3086_ = lean_ctor_get(v_x_3085_, 0);
v_javascriptHash_3087_ = lean_ctor_get(v_x_3085_, 1);
v_props_3088_ = lean_ctor_get(v_x_3085_, 2);
v_range_x3f_3089_ = lean_ctor_get(v_x_3085_, 3);
v_name_x3f_3090_ = lean_ctor_get(v_x_3085_, 4);
v___x_3091_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
lean_inc(v_id_3086_);
v___x_3092_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3092_, 0, v___x_3091_);
lean_ctor_set(v___x_3092_, 1, v_id_3086_);
v___x_3093_ = lean_box(0);
v___x_3094_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3094_, 0, v___x_3092_);
lean_ctor_set(v___x_3094_, 1, v___x_3093_);
v___x_3095_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__1_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
lean_inc(v_javascriptHash_3087_);
v___x_3096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3096_, 0, v___x_3095_);
lean_ctor_set(v___x_3096_, 1, v_javascriptHash_3087_);
v___x_3097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v___x_3093_);
v___x_3098_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__2_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
lean_inc(v_props_3088_);
v___x_3099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3099_, 0, v___x_3098_);
lean_ctor_set(v___x_3099_, 1, v_props_3088_);
v___x_3100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3099_);
lean_ctor_set(v___x_3100_, 1, v___x_3093_);
v___x_3101_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__3_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_));
v___x_3102_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0(v___x_3101_, v_range_x3f_3089_);
v___x_3103_ = ((lean_object*)(l_Lean_Widget_instToJsonUserWidgetDefinition_toJson___closed__0));
v___x_3104_ = l_Lean_Json_opt___at___00Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38__spec__0(v___x_3103_, v_name_x3f_3090_);
v___x_3105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3105_, 0, v___x_3104_);
lean_ctor_set(v___x_3105_, 1, v___x_3093_);
v___x_3106_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3102_);
lean_ctor_set(v___x_3106_, 1, v___x_3105_);
v___x_3107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3107_, 0, v___x_3100_);
lean_ctor_set(v___x_3107_, 1, v___x_3106_);
v___x_3108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3097_);
lean_ctor_set(v___x_3108_, 1, v___x_3107_);
v___x_3109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3109_, 0, v___x_3094_);
lean_ctor_set(v___x_3109_, 1, v___x_3108_);
v___x_3110_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2));
v___x_3111_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(v___x_3109_, v___x_3110_);
v___x_3112_ = l_Lean_Json_mkObj(v___x_3111_);
lean_dec(v___x_3111_);
return v___x_3112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38____boxed(lean_object* v_x_3113_){
_start:
{
lean_object* v_res_3114_; 
v_res_3114_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38_(v_x_3113_);
lean_dec_ref(v_x_3113_);
return v_res_3114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_enc_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object* v_a_3117_, lean_object* v_a_3118_){
_start:
{
lean_object* v_toWidgetInstance_3119_; lean_object* v_range_x3f_3120_; lean_object* v_name_x3f_3121_; lean_object* v_id_3122_; uint64_t v_javascriptHash_3123_; lean_object* v_props_3124_; lean_object* v___x_3125_; lean_object* v_fst_3126_; lean_object* v_snd_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3167_; 
v_toWidgetInstance_3119_ = lean_ctor_get(v_a_3117_, 0);
lean_inc_ref(v_toWidgetInstance_3119_);
v_range_x3f_3120_ = lean_ctor_get(v_a_3117_, 1);
lean_inc(v_range_x3f_3120_);
v_name_x3f_3121_ = lean_ctor_get(v_a_3117_, 2);
lean_inc(v_name_x3f_3121_);
lean_dec_ref(v_a_3117_);
v_id_3122_ = lean_ctor_get(v_toWidgetInstance_3119_, 0);
lean_inc(v_id_3122_);
v_javascriptHash_3123_ = lean_ctor_get_uint64(v_toWidgetInstance_3119_, sizeof(void*)*2);
v_props_3124_ = lean_ctor_get(v_toWidgetInstance_3119_, 1);
lean_inc_ref(v_props_3124_);
lean_dec_ref(v_toWidgetInstance_3119_);
v___x_3125_ = lean_apply_1(v_props_3124_, v_a_3118_);
v_fst_3126_ = lean_ctor_get(v___x_3125_, 0);
v_snd_3127_ = lean_ctor_get(v___x_3125_, 1);
v_isSharedCheck_3167_ = !lean_is_exclusive(v___x_3125_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3129_ = v___x_3125_;
v_isShared_3130_ = v_isSharedCheck_3167_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_snd_3127_);
lean_inc(v_fst_3126_);
lean_dec(v___x_3125_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3167_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
uint8_t v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___y_3137_; lean_object* v_fst_3138_; lean_object* v_snd_3139_; lean_object* v_fst_3146_; 
v___x_3131_ = 1;
v___x_3132_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_3122_, v___x_3131_);
v___x_3133_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3132_);
v___x_3134_ = lean_uint64_to_nat(v_javascriptHash_3123_);
v___x_3135_ = l_Lean_bignumToJson(v___x_3134_);
lean_dec(v___x_3134_);
if (!lean_is_scalar(v_range_x3f_3120_))
{
lean_object* v_val_3158_; lean_object* v___x_3160_; uint8_t v_isShared_3161_; uint8_t v_isSharedCheck_3166_; 
v_val_3158_ = lean_ctor_get(v_range_x3f_3120_, 0);
v_isSharedCheck_3166_ = !lean_is_exclusive(v_range_x3f_3120_);
if (v_isSharedCheck_3166_ == 0)
{
v___x_3160_ = v_range_x3f_3120_;
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
else
{
lean_inc(v_val_3158_);
lean_dec(v_range_x3f_3120_);
v___x_3160_ = lean_box(0);
v_isShared_3161_ = v_isSharedCheck_3166_;
goto v_resetjp_3159_;
}
v_resetjp_3159_:
{
lean_object* v___x_3162_; lean_object* v___x_3164_; 
v___x_3162_ = l_Lean_Lsp_instToJsonRange_toJson(v_val_3158_);
if (v_isShared_3161_ == 0)
{
lean_ctor_set(v___x_3160_, 0, v___x_3162_);
v___x_3164_ = v___x_3160_;
goto v_reusejp_3163_;
}
else
{
lean_object* v_reuseFailAlloc_3165_; 
v_reuseFailAlloc_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3165_, 0, v___x_3162_);
v___x_3164_ = v_reuseFailAlloc_3165_;
goto v_reusejp_3163_;
}
v_reusejp_3163_:
{
v_fst_3146_ = v___x_3164_;
goto v___jp_3145_;
}
}
}
else
{
lean_object* v___x_3157_; 
v___x_3157_ = lean_box(0);
v_fst_3146_ = v___x_3157_;
goto v___jp_3145_;
}
v___jp_3136_:
{
lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3143_; 
v___x_3140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3140_, 0, v___x_3133_);
lean_ctor_set(v___x_3140_, 1, v___x_3135_);
lean_ctor_set(v___x_3140_, 2, v_fst_3126_);
lean_ctor_set(v___x_3140_, 3, v___y_3137_);
lean_ctor_set(v___x_3140_, 4, v_fst_3138_);
v___x_3141_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_38_(v___x_3140_);
lean_dec_ref_known(v___x_3140_, 5);
if (v_isShared_3130_ == 0)
{
lean_ctor_set(v___x_3129_, 1, v_snd_3139_);
lean_ctor_set(v___x_3129_, 0, v___x_3141_);
v___x_3143_ = v___x_3129_;
goto v_reusejp_3142_;
}
else
{
lean_object* v_reuseFailAlloc_3144_; 
v_reuseFailAlloc_3144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3144_, 0, v___x_3141_);
lean_ctor_set(v_reuseFailAlloc_3144_, 1, v_snd_3139_);
v___x_3143_ = v_reuseFailAlloc_3144_;
goto v_reusejp_3142_;
}
v_reusejp_3142_:
{
return v___x_3143_;
}
}
v___jp_3145_:
{
if (!lean_is_scalar(v_name_x3f_3121_))
{
lean_object* v_val_3148_; lean_object* v___x_3150_; uint8_t v_isShared_3151_; uint8_t v_isSharedCheck_3156_; 
v_val_3148_ = lean_ctor_get(v_name_x3f_3121_, 0);
v_isSharedCheck_3156_ = !lean_is_exclusive(v_name_x3f_3121_);
if (v_isSharedCheck_3156_ == 0)
{
v___x_3150_ = v_name_x3f_3121_;
v_isShared_3151_ = v_isSharedCheck_3156_;
goto v_resetjp_3149_;
}
else
{
lean_inc(v_val_3148_);
lean_dec(v_name_x3f_3121_);
v___x_3150_ = lean_box(0);
v_isShared_3151_ = v_isSharedCheck_3156_;
goto v_resetjp_3149_;
}
v_resetjp_3149_:
{
lean_object* v___x_3152_; lean_object* v___x_3154_; 
v___x_3152_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3152_, 0, v_val_3148_);
if (v_isShared_3151_ == 0)
{
lean_ctor_set(v___x_3150_, 0, v___x_3152_);
v___x_3154_ = v___x_3150_;
goto v_reusejp_3153_;
}
else
{
lean_object* v_reuseFailAlloc_3155_; 
v_reuseFailAlloc_3155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3155_, 0, v___x_3152_);
v___x_3154_ = v_reuseFailAlloc_3155_;
goto v_reusejp_3153_;
}
v_reusejp_3153_:
{
v___y_3137_ = v_fst_3146_;
v_fst_3138_ = v___x_3154_;
v_snd_3139_ = v_snd_3127_;
goto v___jp_3136_;
}
}
}
else
{
lean_object* v___x_3147_; 
v___x_3147_ = lean_box(0);
v___y_3137_ = v_fst_3146_;
v_fst_3138_ = v___x_3147_;
v_snd_3139_ = v_snd_3127_;
goto v___jp_3136_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object* v_props_3168_, lean_object* v___y_3169_){
_start:
{
lean_object* v___x_3170_; 
v___x_3170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3170_, 0, v_props_3168_);
lean_ctor_set(v___x_3170_, 1, v___y_3169_);
return v___x_3170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object* v_j_3171_){
_start:
{
lean_object* v___y_3172_; uint8_t v___y_3173_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16_(v_j_3171_);
v___y_3172_ = _res.v0;
v___y_3173_ = _res.v1;
}
if (v___y_3173_ == 0)
{
uint8_t v_tag_3174_; 
v_tag_3174_ = 0;
struct lean_results_1 _res = {v___y_3172_, v_tag_3174_};
return _res;
}
else
{
lean_object* v_id_3175_; lean_object* v_javascriptHash_3176_; lean_object* v_props_3177_; lean_object* v_range_x3f_3178_; lean_object* v_name_x3f_3179_; lean_object* v___y_3180_; uint8_t v___y_3181_; 
v_id_3175_ = lean_ctor_get(v___y_3172_, 0);
lean_inc(v_id_3175_);
v_javascriptHash_3176_ = lean_ctor_get(v___y_3172_, 1);
lean_inc(v_javascriptHash_3176_);
v_props_3177_ = lean_ctor_get(v___y_3172_, 2);
lean_inc(v_props_3177_);
v_range_x3f_3178_ = lean_ctor_get(v___y_3172_, 3);
lean_inc(v_range_x3f_3178_);
v_name_x3f_3179_ = lean_ctor_get(v___y_3172_, 4);
lean_inc(v_name_x3f_3179_);
lean_dec(v___y_3172_);
{
struct lean_results_1 _res = l_Lean_Name_fromJson_x3f(v_id_3175_);
v___y_3180_ = _res.v0;
v___y_3181_ = _res.v1;
}
if (v___y_3181_ == 0)
{
uint8_t v_tag_3182_; 
lean_dec(v_name_x3f_3179_);
lean_dec(v_range_x3f_3178_);
lean_dec(v_props_3177_);
lean_dec(v_javascriptHash_3176_);
v_tag_3182_ = 0;
struct lean_results_1 _res = {v___y_3180_, v_tag_3182_};
return _res;
}
else
{
lean_object* v___y_3183_; uint8_t v___y_3184_; 
{
struct lean_results_1 _res = l_Lean_UInt64_fromJson_x3f(v_javascriptHash_3176_);
v___y_3183_ = _res.v0;
v___y_3184_ = _res.v1;
}
if (v___y_3184_ == 0)
{
uint8_t v_tag_3185_; 
lean_dec(v___y_3180_);
lean_dec(v_name_x3f_3179_);
lean_dec(v_range_x3f_3178_);
lean_dec(v_props_3177_);
v_tag_3185_ = 0;
struct lean_results_1 _res = {v___y_3183_, v_tag_3185_};
return _res;
}
else
{
lean_object* v___f_3186_; lean_object* v___y_3188_; lean_object* v_____do__lift_3189_; lean_object* v_____do__lift_3195_; 
v___f_3186_ = lean_alloc_closure((void*)(l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg___lam__0_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_), 2, 1);
lean_closure_set(v___f_3186_, 0, v_props_3177_);
if (!lean_is_scalar(v_range_x3f_3178_))
{
lean_object* v_val_3209_; lean_object* v___x_3211_; uint8_t v_isShared_3212_; uint8_t v_isSharedCheck_3219_; 
v_val_3209_ = lean_ctor_get(v_range_x3f_3178_, 0);
v_isSharedCheck_3219_ = !lean_is_exclusive(v_range_x3f_3178_);
if (v_isSharedCheck_3219_ == 0)
{
v___x_3211_ = v_range_x3f_3178_;
v_isShared_3212_ = v_isSharedCheck_3219_;
goto v_resetjp_3210_;
}
else
{
lean_inc(v_val_3209_);
lean_dec(v_range_x3f_3178_);
v___x_3211_ = lean_box(0);
v_isShared_3212_ = v_isSharedCheck_3219_;
goto v_resetjp_3210_;
}
v_resetjp_3210_:
{
lean_object* v___y_3213_; uint8_t v___y_3214_; 
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonRange_fromJson(v_val_3209_);
v___y_3213_ = _res.v0;
v___y_3214_ = _res.v1;
}
lean_dec(v_val_3209_);
if (v___y_3214_ == 0)
{
uint8_t v_tag_3215_; 
lean_del_object(v___x_3211_);
lean_dec_ref(v___f_3186_);
lean_dec(v___y_3183_);
lean_dec(v___y_3180_);
lean_dec(v_name_x3f_3179_);
v_tag_3215_ = 0;
struct lean_results_1 _res = {v___y_3213_, v_tag_3215_};
return _res;
}
else
{
lean_object* v___x_3217_; 
if (v_isShared_3212_ == 0)
{
lean_ctor_set(v___x_3211_, 0, v___y_3213_);
v___x_3217_ = v___x_3211_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v___y_3213_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
v_____do__lift_3195_ = v___x_3217_;
goto v___jp_3194_;
}
}
}
}
else
{
lean_object* v___x_3208_; 
v___x_3208_ = lean_box(0);
v_____do__lift_3195_ = v___x_3208_;
goto v___jp_3194_;
}
v___jp_3187_:
{
lean_object* v___x_3190_; uint64_t v___x_3191_; lean_object* v___x_3192_; uint8_t v_tag_3193_; 
v___x_3190_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_3190_, 0, v___y_3180_);
lean_ctor_set(v___x_3190_, 1, v___f_3186_);
v___x_3191_ = lean_unbox_uint64(v___y_3183_);
lean_dec(v___y_3183_);
lean_ctor_set_uint64(v___x_3190_, sizeof(void*)*2, v___x_3191_);
v___x_3192_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3192_, 0, v___x_3190_);
lean_ctor_set(v___x_3192_, 1, v___y_3188_);
lean_ctor_set(v___x_3192_, 2, v_____do__lift_3189_);
v_tag_3193_ = 1;
struct lean_results_1 _res = {v___x_3192_, v_tag_3193_};
return _res;
}
v___jp_3194_:
{
if (!lean_is_scalar(v_name_x3f_3179_))
{
lean_object* v_val_3197_; lean_object* v___x_3199_; uint8_t v_isShared_3200_; uint8_t v_isSharedCheck_3207_; 
v_val_3197_ = lean_ctor_get(v_name_x3f_3179_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_name_x3f_3179_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3199_ = v_name_x3f_3179_;
v_isShared_3200_ = v_isSharedCheck_3207_;
goto v_resetjp_3198_;
}
else
{
lean_inc(v_val_3197_);
lean_dec(v_name_x3f_3179_);
v___x_3199_ = lean_box(0);
v_isShared_3200_ = v_isSharedCheck_3207_;
goto v_resetjp_3198_;
}
v_resetjp_3198_:
{
lean_object* v___y_3201_; uint8_t v___y_3202_; 
{
struct lean_results_1 _res = l_Lean_Json_getStr_x3f(v_val_3197_);
v___y_3201_ = _res.v0;
v___y_3202_ = _res.v1;
}
lean_dec(v_val_3197_);
if (v___y_3202_ == 0)
{
uint8_t v_tag_3203_; 
lean_del_object(v___x_3199_);
lean_dec(v_____do__lift_3195_);
lean_dec_ref(v___f_3186_);
lean_dec(v___y_3183_);
lean_dec(v___y_3180_);
v_tag_3203_ = 0;
struct lean_results_1 _res = {v___y_3201_, v_tag_3203_};
return _res;
}
else
{
lean_object* v___x_3205_; 
if (v_isShared_3200_ == 0)
{
lean_ctor_set(v___x_3199_, 0, v___y_3201_);
v___x_3205_ = v___x_3199_;
goto v_reusejp_3204_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___y_3201_);
v___x_3205_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3204_;
}
v_reusejp_3204_:
{
v___y_3188_ = v_____do__lift_3195_;
v_____do__lift_3189_ = v___x_3205_;
goto v___jp_3187_;
}
}
}
}
else
{
lean_object* v___x_3196_; 
v___x_3196_ = lean_box(0);
v___y_3188_ = v_____do__lift_3195_;
v_____do__lift_3189_ = v___x_3196_;
goto v___jp_3187_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed(lean_object* v_j_3220_){
_start:
{
lean_object* v_res_3221_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(v_j_3220_);
v_res_3221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3221_, 0, _res.v0);
}
lean_dec(v_j_3220_);
return v_res_3221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(lean_object* v_j_3222_, lean_object* v_a_3223_){
_start:
{
return l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(v_j_3222_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1____boxed(lean_object* v_j_3226_, lean_object* v_a_3227_){
_start:
{
lean_object* v_res_3228_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(v_j_3226_, v_a_3227_);
v_res_3228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3228_, 0, _res.v0);
}
lean_dec_ref(v_a_3227_);
lean_dec(v_j_3226_);
return v_res_3228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_(lean_object* v_json_3236_){
_start:
{
lean_object* v___x_3237_; lean_object* v___y_3238_; uint8_t v___y_3239_; uint8_t v_tag_3240_; 
v___x_3237_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_));
{
struct lean_results_1 _res = l_Lean_Json_getObjValAs_x3f___at___00Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_3273022877____hygCtx___hyg_16__spec__0(v_json_3236_, v___x_3237_);
v___y_3238_ = _res.v0;
v___y_3239_ = _res.v1;
}
v_tag_3240_ = 1;
struct lean_results_1 _res = {v___y_3238_, v_tag_3240_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10____boxed(lean_object* v_json_3241_){
_start:
{
lean_object* v_res_3242_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_(v_json_3241_);
v_res_3242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3242_, 0, _res.v0);
}
lean_dec(v_json_3241_);
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_32_(lean_object* v_x_3245_){
_start:
{
lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; 
v___x_3246_ = ((lean_object*)(l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson___closed__0_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_));
v___x_3247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3246_);
lean_ctor_set(v___x_3247_, 1, v_x_3245_);
v___x_3248_ = lean_box(0);
v___x_3249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3249_, 0, v___x_3247_);
lean_ctor_set(v___x_3249_, 1, v___x_3248_);
v___x_3250_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3250_, 0, v___x_3249_);
lean_ctor_set(v___x_3250_, 1, v___x_3248_);
v___x_3251_ = ((lean_object*)(l_Lean_Widget_instToJsonGetWidgetSourceParams_toJson___closed__2));
v___x_3252_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00Lean_Widget_instToJsonGetWidgetSourceParams_toJson_spec__0(v___x_3250_, v___x_3251_);
v___x_3253_ = l_Lean_Json_mkObj(v___x_3252_);
lean_dec(v___x_3252_);
return v___x_3253_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1(size_t v_sz_3256_, size_t v_i_3257_, lean_object* v_bs_3258_){
_start:
{
uint8_t v___x_3259_; 
v___x_3259_ = lean_usize_dec_lt(v_i_3257_, v_sz_3256_);
if (v___x_3259_ == 0)
{
return v_bs_3258_;
}
else
{
lean_object* v_v_3260_; lean_object* v___x_3261_; lean_object* v_bs_x27_3262_; size_t v___x_3263_; size_t v___x_3264_; lean_object* v___x_3265_; 
v_v_3260_ = lean_array_uget(v_bs_3258_, v_i_3257_);
v___x_3261_ = lean_unsigned_to_nat(0u);
v_bs_x27_3262_ = lean_array_uset(v_bs_3258_, v_i_3257_, v___x_3261_);
v___x_3263_ = ((size_t)1ULL);
v___x_3264_ = lean_usize_add(v_i_3257_, v___x_3263_);
v___x_3265_ = lean_array_uset(v_bs_x27_3262_, v_i_3257_, v_v_3260_);
v_i_3257_ = v___x_3264_;
v_bs_3258_ = v___x_3265_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1___boxed(lean_object* v_sz_3267_, lean_object* v_i_3268_, lean_object* v_bs_3269_){
_start:
{
size_t v_sz_boxed_3270_; size_t v_i_boxed_3271_; lean_object* v_res_3272_; 
v_sz_boxed_3270_ = lean_unbox_usize(v_sz_3267_);
lean_dec(v_sz_3267_);
v_i_boxed_3271_ = lean_unbox_usize(v_i_3268_);
lean_dec(v_i_3268_);
v_res_3272_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1(v_sz_boxed_3270_, v_i_boxed_3271_, v_bs_3269_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(lean_object* v_a_3273_){
_start:
{
size_t v_sz_3274_; size_t v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; 
v_sz_3274_ = lean_array_size(v_a_3273_);
v___x_3275_ = ((size_t)0ULL);
v___x_3276_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1_spec__1(v_sz_3274_, v___x_3275_, v_a_3273_);
v___x_3277_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3277_, 0, v___x_3276_);
return v___x_3277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(size_t v_sz_3278_, size_t v_i_3279_, lean_object* v_bs_3280_, lean_object* v___y_3281_){
_start:
{
uint8_t v___x_3282_; 
v___x_3282_ = lean_usize_dec_lt(v_i_3279_, v_sz_3278_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; 
v___x_3283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3283_, 0, v_bs_3280_);
lean_ctor_set(v___x_3283_, 1, v___y_3281_);
return v___x_3283_;
}
else
{
lean_object* v_v_3284_; lean_object* v___x_3285_; lean_object* v_fst_3286_; lean_object* v_snd_3287_; lean_object* v___x_3288_; lean_object* v_bs_x27_3289_; size_t v___x_3290_; size_t v___x_3291_; lean_object* v___x_3292_; 
v_v_3284_ = lean_array_uget_borrowed(v_bs_3280_, v_i_3279_);
lean_inc(v_v_3284_);
v___x_3285_ = l_Lean_Widget_instRpcEncodablePanelWidgetInstance_enc_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(v_v_3284_, v___y_3281_);
v_fst_3286_ = lean_ctor_get(v___x_3285_, 0);
lean_inc(v_fst_3286_);
v_snd_3287_ = lean_ctor_get(v___x_3285_, 1);
lean_inc(v_snd_3287_);
lean_dec_ref(v___x_3285_);
v___x_3288_ = lean_unsigned_to_nat(0u);
v_bs_x27_3289_ = lean_array_uset(v_bs_3280_, v_i_3279_, v___x_3288_);
v___x_3290_ = ((size_t)1ULL);
v___x_3291_ = lean_usize_add(v_i_3279_, v___x_3290_);
v___x_3292_ = lean_array_uset(v_bs_x27_3289_, v_i_3279_, v_fst_3286_);
v_i_3279_ = v___x_3291_;
v_bs_3280_ = v___x_3292_;
v___y_3281_ = v_snd_3287_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___boxed(lean_object* v_sz_3294_, lean_object* v_i_3295_, lean_object* v_bs_3296_, lean_object* v___y_3297_){
_start:
{
size_t v_sz_boxed_3298_; size_t v_i_boxed_3299_; lean_object* v_res_3300_; 
v_sz_boxed_3298_ = lean_unbox_usize(v_sz_3294_);
lean_dec(v_sz_3294_);
v_i_boxed_3299_ = lean_unbox_usize(v_i_3295_);
lean_dec(v_i_3295_);
v_res_3300_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(v_sz_boxed_3298_, v_i_boxed_3299_, v_bs_3296_, v___y_3297_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(lean_object* v_a_3301_, lean_object* v_a_3302_){
_start:
{
size_t v_sz_3303_; size_t v___x_3304_; lean_object* v___x_3305_; lean_object* v_fst_3306_; lean_object* v_snd_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3316_; 
v_sz_3303_ = lean_array_size(v_a_3301_);
v___x_3304_ = ((size_t)0ULL);
v___x_3305_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(v_sz_3303_, v___x_3304_, v_a_3301_, v_a_3302_);
v_fst_3306_ = lean_ctor_get(v___x_3305_, 0);
v_snd_3307_ = lean_ctor_get(v___x_3305_, 1);
v_isSharedCheck_3316_ = !lean_is_exclusive(v___x_3305_);
if (v_isSharedCheck_3316_ == 0)
{
v___x_3309_ = v___x_3305_;
v_isShared_3310_ = v_isSharedCheck_3316_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_snd_3307_);
lean_inc(v_fst_3306_);
lean_dec(v___x_3305_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3316_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3311_; lean_object* v___x_3312_; lean_object* v___x_3314_; 
v___x_3311_ = l_Lean_Array_toJson___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(v_fst_3306_);
v___x_3312_ = l_Lean_Widget_instToJsonRpcEncodablePacket_toJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_32_(v___x_3311_);
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 0, v___x_3312_);
v___x_3314_ = v___x_3309_;
goto v_reusejp_3313_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v___x_3312_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v_snd_3307_);
v___x_3314_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3313_;
}
v_reusejp_3313_:
{
return v___x_3314_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg(size_t v_sz_3317_, size_t v_i_3318_, lean_object* v_bs_3319_){
_start:
{
uint8_t v___x_3320_; 
v___x_3320_ = lean_usize_dec_lt(v_i_3318_, v_sz_3317_);
if (v___x_3320_ == 0)
{
uint8_t v_tag_3321_; 
v_tag_3321_ = 1;
struct lean_results_1 _res = {v_bs_3319_, v_tag_3321_};
return _res;
}
else
{
lean_object* v_v_3322_; lean_object* v___y_3323_; uint8_t v___y_3324_; 
v_v_3322_ = lean_array_uget_borrowed(v_bs_3319_, v_i_3318_);
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodablePanelWidgetInstance_dec___redArg_00___x40_Lean_Widget_UserWidget_3433604829____hygCtx___hyg_1_(v_v_3322_);
v___y_3323_ = _res.v0;
v___y_3324_ = _res.v1;
}
if (v___y_3324_ == 0)
{
uint8_t v_tag_3325_; 
lean_dec_ref(v_bs_3319_);
v_tag_3325_ = 0;
struct lean_results_1 _res = {v___y_3323_, v_tag_3325_};
return _res;
}
else
{
lean_object* v___x_3326_; lean_object* v_bs_x27_3327_; size_t v___x_3328_; size_t v___x_3329_; lean_object* v___x_3330_; 
v___x_3326_ = lean_unsigned_to_nat(0u);
v_bs_x27_3327_ = lean_array_uset(v_bs_3319_, v_i_3318_, v___x_3326_);
v___x_3328_ = ((size_t)1ULL);
v___x_3329_ = lean_usize_add(v_i_3318_, v___x_3328_);
v___x_3330_ = lean_array_uset(v_bs_x27_3327_, v_i_3318_, v___y_3323_);
v_i_3318_ = v___x_3329_;
v_bs_3319_ = v___x_3330_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg___boxed(lean_object* v_sz_3333_, lean_object* v_i_3334_, lean_object* v_bs_3335_){
_start:
{
size_t v_sz_boxed_3336_; size_t v_i_boxed_3337_; lean_object* v_res_3338_; 
v_sz_boxed_3336_ = lean_unbox_usize(v_sz_3333_);
lean_dec(v_sz_3333_);
v_i_boxed_3337_ = lean_unbox_usize(v_i_3334_);
lean_dec(v_i_3334_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg(v_sz_boxed_3336_, v_i_boxed_3337_, v_bs_3335_);
v_res_3338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3338_, 0, _res.v0);
}
return v_res_3338_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0(size_t v_sz_3339_, size_t v_i_3340_, lean_object* v_bs_3341_){
_start:
{
uint8_t v___x_3342_; 
v___x_3342_ = lean_usize_dec_lt(v_i_3340_, v_sz_3339_);
if (v___x_3342_ == 0)
{
uint8_t v_tag_3343_; 
v_tag_3343_ = 1;
struct lean_results_1 _res = {v_bs_3341_, v_tag_3343_};
return _res;
}
else
{
lean_object* v_v_3344_; lean_object* v___x_3345_; lean_object* v_bs_x27_3346_; size_t v___x_3347_; size_t v___x_3348_; lean_object* v___x_3349_; 
v_v_3344_ = lean_array_uget(v_bs_3341_, v_i_3340_);
v___x_3345_ = lean_unsigned_to_nat(0u);
v_bs_x27_3346_ = lean_array_uset(v_bs_3341_, v_i_3340_, v___x_3345_);
v___x_3347_ = ((size_t)1ULL);
v___x_3348_ = lean_usize_add(v_i_3340_, v___x_3347_);
v___x_3349_ = lean_array_uset(v_bs_x27_3346_, v_i_3340_, v_v_3344_);
v_i_3340_ = v___x_3348_;
v_bs_3341_ = v___x_3349_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0___boxed(lean_object* v_sz_3352_, lean_object* v_i_3353_, lean_object* v_bs_3354_){
_start:
{
size_t v_sz_boxed_3355_; size_t v_i_boxed_3356_; lean_object* v_res_3357_; 
v_sz_boxed_3355_ = lean_unbox_usize(v_sz_3352_);
lean_dec(v_sz_3352_);
v_i_boxed_3356_ = lean_unbox_usize(v_i_3353_);
lean_dec(v_i_3353_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0(v_sz_boxed_3355_, v_i_boxed_3356_, v_bs_3354_);
v_res_3357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3357_, 0, _res.v0);
}
return v_res_3357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(lean_object* v_x_3359_){
_start:
{
if (lean_obj_tag(v_x_3359_) == 4)
{
lean_object* v_elems_3360_; size_t v_sz_3361_; size_t v___x_3362_; 
v_elems_3360_ = lean_ctor_get(v_x_3359_, 0);
lean_inc_ref(v_elems_3360_);
lean_dec_ref_known(v_x_3359_, 1);
v_sz_3361_ = lean_array_size(v_elems_3360_);
v___x_3362_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0_spec__0(v_sz_3361_, v___x_3362_, v_elems_3360_);
}
else
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___x_3370_; uint8_t v_tag_3371_; 
v___x_3365_ = ((lean_object*)(l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___closed__0));
v___x_3366_ = lean_unsigned_to_nat(80u);
v___x_3367_ = l_Lean_Json_pretty(v_x_3359_, v___x_3366_);
v___x_3368_ = lean_string_append(v___x_3365_, v___x_3367_);
lean_dec_ref(v___x_3367_);
v___x_3369_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1));
v___x_3370_ = lean_string_append(v___x_3368_, v___x_3369_);
v_tag_3371_ = 0;
struct lean_results_1 _res = {v___x_3370_, v_tag_3371_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0___boxed(lean_object* v_x_3372_){
_start:
{
lean_object* v_res_3373_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(v_x_3372_);
v_res_3373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3373_, 0, _res.v0);
}
return v_res_3373_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(lean_object* v_j_3374_, lean_object* v_a_3375_){
_start:
{
lean_object* v___y_3376_; uint8_t v___y_3377_; 
{
struct lean_results_1 _res = l_Lean_Widget_instFromJsonRpcEncodablePacket_fromJson_00___x40_Lean_Widget_UserWidget_629054736____hygCtx___hyg_10_(v_j_3374_);
v___y_3376_ = _res.v0;
v___y_3377_ = _res.v1;
}
if (v___y_3377_ == 0)
{
uint8_t v_tag_3378_; 
v_tag_3378_ = 0;
struct lean_results_1 _res = {v___y_3376_, v_tag_3378_};
return _res;
}
else
{
lean_object* v___y_3379_; uint8_t v___y_3380_; 
{
struct lean_results_1 _res = l_Lean_Array_fromJson_x3f___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__0(v___y_3376_);
v___y_3379_ = _res.v0;
v___y_3380_ = _res.v1;
}
if (v___y_3380_ == 0)
{
uint8_t v_tag_3381_; 
v_tag_3381_ = 0;
struct lean_results_1 _res = {v___y_3379_, v_tag_3381_};
return _res;
}
else
{
size_t v_sz_3382_; size_t v___x_3383_; lean_object* v___y_3384_; uint8_t v___y_3385_; 
v_sz_3382_ = lean_array_size(v___y_3379_);
v___x_3383_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg(v_sz_3382_, v___x_3383_, v___y_3379_);
v___y_3384_ = _res.v0;
v___y_3385_ = _res.v1;
}
if (v___y_3385_ == 0)
{
uint8_t v_tag_3386_; 
v_tag_3386_ = 0;
struct lean_results_1 _res = {v___y_3384_, v_tag_3386_};
return _res;
}
else
{
uint8_t v_tag_3387_; 
v_tag_3387_ = 1;
struct lean_results_1 _res = {v___y_3384_, v_tag_3387_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1____boxed(lean_object* v_j_3388_, lean_object* v_a_3389_){
_start:
{
lean_object* v_res_3390_; 
{
struct lean_results_1 _res = l_Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(v_j_3388_, v_a_3389_);
v_res_3390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3390_, 0, _res.v0);
}
lean_dec_ref(v_a_3389_);
lean_dec(v_j_3388_);
return v_res_3390_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(size_t v_sz_3391_, size_t v_i_3392_, lean_object* v_bs_3393_, lean_object* v___y_3394_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___redArg(v_sz_3391_, v_i_3392_, v_bs_3393_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1___boxed(lean_object* v_sz_3397_, lean_object* v_i_3398_, lean_object* v_bs_3399_, lean_object* v___y_3400_){
_start:
{
size_t v_sz_boxed_3401_; size_t v_i_boxed_3402_; lean_object* v_res_3403_; 
v_sz_boxed_3401_ = lean_unbox_usize(v_sz_3397_);
lean_dec(v_sz_3397_);
v_i_boxed_3402_ = lean_unbox_usize(v_i_3398_);
lean_dec(v_i_3398_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_instRpcEncodableGetWidgetsResponse_dec_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1__spec__1(v_sz_boxed_3401_, v_i_boxed_3402_, v_bs_3399_, v___y_3400_);
v_res_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3403_, 0, _res.v0);
}
lean_dec_ref(v___y_3400_);
return v_res_3403_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg(lean_object* v_x_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_){
_start:
{
if (lean_ptr_tag(v_x_3410_) == 0)
{
lean_object* v_a_3416_; lean_object* v___x_3417_; 
v_a_3416_ = lean_ctor_get(v_x_3410_, 0);
lean_inc(v_a_3416_);
lean_dec_ref_known(v_x_3410_, 1);
v___x_3417_ = l_Lean_stringToMessageData(v_a_3416_);
return l_Lean_throwError___at___00Lean_throwAttrMustBeGlobal___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__4_spec__6___redArg(v___x_3417_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_);
}
else
{
lean_object* v_a_3420_; uint8_t v_tag_3421_; 
v_a_3420_ = lean_ctor_get(v_x_3410_, 0);
lean_inc(v_a_3420_);
lean_dec_ref_known(v_x_3410_, 1);
v_tag_3421_ = 0;
struct lean_results_1 _res = {v_a_3420_, v_tag_3421_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg___boxed(lean_object* v_x_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_){
_start:
{
lean_object* v_res_3428_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg(v_x_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_);
v_res_3428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3428_, 0, _res.v0);
}
lean_dec(v___y_3426_);
lean_dec_ref(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec_ref(v___y_3423_);
return v_res_3428_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0(lean_object* v_id_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_){
_start:
{
lean_object* v___x_3435_; lean_object* v_env_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3435_ = lean_st_ref_get(v___y_3433_);
v_env_3436_ = lean_ctor_get(v___x_3435_, 0);
lean_inc_ref(v_env_3436_);
lean_dec(v___x_3435_);
v___x_3437_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3432_);
v___x_3438_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1));
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_env_3436_, v___x_3437_, v___x_3438_, v_id_3429_);
v___x_3439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3439_, 0, _res.v0);
}
lean_dec_ref(v___x_3437_);
lean_dec_ref(v_env_3436_);
return l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg(v___x_3439_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0___boxed(lean_object* v_id_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v_res_3448_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0(v_id_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
v_res_3448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3448_, 0, _res.v0);
}
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
return v_res_3448_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1(lean_object* v___x_3449_, size_t v_sz_3450_, size_t v_i_3451_, lean_object* v_bs_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_){
_start:
{
uint8_t v___x_3458_; 
v___x_3458_ = lean_usize_dec_lt(v_i_3451_, v_sz_3450_);
if (v___x_3458_ == 0)
{
uint8_t v_tag_3459_; 
v_tag_3459_ = 0;
struct lean_results_1 _res = {v_bs_3452_, v_tag_3459_};
return _res;
}
else
{
lean_object* v_v_3460_; lean_object* v_id_3461_; lean_object* v___x_3462_; lean_object* v_bs_x27_3463_; lean_object* v_a_3465_; uint8_t v___x_3475_; lean_object* v___x_3476_; 
v_v_3460_ = lean_array_uget(v_bs_3452_, v_i_3451_);
v_id_3461_ = lean_ctor_get(v_v_3460_, 0);
v___x_3462_ = lean_unsigned_to_nat(0u);
v_bs_x27_3463_ = lean_array_uset(v_bs_3452_, v_i_3451_, v___x_3462_);
v___x_3475_ = 0;
v___x_3476_ = l_Lean_Environment_find_x3f(v___x_3449_, v_id_3461_, v___x_3475_);
if (!lean_is_scalar(v___x_3476_))
{
lean_object* v_val_3477_; lean_object* v___x_3479_; uint8_t v_isShared_3480_; uint8_t v_isSharedCheck_3491_; 
v_val_3477_ = lean_ctor_get(v___x_3476_, 0);
v_isSharedCheck_3491_ = !lean_is_exclusive(v___x_3476_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3479_ = v___x_3476_;
v_isShared_3480_ = v_isSharedCheck_3491_;
goto v_resetjp_3478_;
}
else
{
lean_inc(v_val_3477_);
lean_dec(v___x_3476_);
v___x_3479_ = lean_box(0);
v_isShared_3480_ = v_isSharedCheck_3491_;
goto v_resetjp_3478_;
}
v_resetjp_3478_:
{
lean_object* v___x_3481_; lean_object* v___x_3482_; uint8_t v___x_3483_; 
v___x_3481_ = l_Lean_ConstantInfo_type(v_val_3477_);
lean_dec(v_val_3477_);
v___x_3482_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1));
v___x_3483_ = l_Lean_Expr_isConstOf(v___x_3481_, v___x_3482_);
lean_dec_ref(v___x_3481_);
if (v___x_3483_ == 0)
{
lean_del_object(v___x_3479_);
goto v___jp_3473_;
}
else
{
lean_object* v___y_3484_; uint8_t v___y_3485_; 
lean_inc(v_id_3461_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0(v_id_3461_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_);
v___y_3484_ = _res.v0;
v___y_3485_ = _res.v1;
}
if (v___y_3485_ == 0)
{
lean_object* v_name_3486_; lean_object* v___x_3488_; 
v_name_3486_ = lean_ctor_get(v___y_3484_, 0);
lean_inc_ref(v_name_3486_);
lean_dec(v___y_3484_);
if (v_isShared_3480_ == 0)
{
lean_ctor_set(v___x_3479_, 0, v_name_3486_);
v___x_3488_ = v___x_3479_;
goto v_reusejp_3487_;
}
else
{
lean_object* v_reuseFailAlloc_3489_; 
v_reuseFailAlloc_3489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3489_, 0, v_name_3486_);
v___x_3488_ = v_reuseFailAlloc_3489_;
goto v_reusejp_3487_;
}
v_reusejp_3487_:
{
v_a_3465_ = v___x_3488_;
goto v___jp_3464_;
}
}
else
{
uint8_t v_tag_3490_; 
lean_del_object(v___x_3479_);
lean_dec_ref(v_bs_x27_3463_);
lean_dec(v_v_3460_);
v_tag_3490_ = 1;
struct lean_results_1 _res = {v___y_3484_, v_tag_3490_};
return _res;
}
}
}
}
else
{
goto v___jp_3473_;
}
v___jp_3464_:
{
lean_object* v___x_3466_; lean_object* v___x_3467_; size_t v___x_3468_; size_t v___x_3469_; lean_object* v___x_3470_; 
v___x_3466_ = lean_box(0);
v___x_3467_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3467_, 0, v_v_3460_);
lean_ctor_set(v___x_3467_, 1, v___x_3466_);
lean_ctor_set(v___x_3467_, 2, v_a_3465_);
v___x_3468_ = ((size_t)1ULL);
v___x_3469_ = lean_usize_add(v_i_3451_, v___x_3468_);
v___x_3470_ = lean_array_uset(v_bs_x27_3463_, v_i_3451_, v___x_3467_);
v_i_3451_ = v___x_3469_;
v_bs_3452_ = v___x_3470_;
goto _start;
}
v___jp_3473_:
{
lean_object* v___x_3474_; 
v___x_3474_ = lean_box(0);
v_a_3465_ = v___x_3474_;
goto v___jp_3464_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1___boxed(lean_object* v___x_3492_, lean_object* v_sz_3493_, lean_object* v_i_3494_, lean_object* v_bs_3495_, lean_object* v___y_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_){
_start:
{
size_t v_sz_boxed_3501_; size_t v_i_boxed_3502_; lean_object* v_res_3503_; 
v_sz_boxed_3501_ = lean_unbox_usize(v_sz_3493_);
lean_dec(v_sz_3493_);
v_i_boxed_3502_ = lean_unbox_usize(v_i_3494_);
lean_dec(v_i_3494_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1(v___x_3492_, v_sz_boxed_3501_, v_i_boxed_3502_, v_bs_3495_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_);
v_res_3503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3503_, 0, _res.v0);
}
lean_dec(v___y_3499_);
lean_dec_ref(v___y_3498_);
lean_dec(v___y_3497_);
lean_dec_ref(v___y_3496_);
lean_dec_ref(v___x_3492_);
return v_res_3503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2(lean_object* v___x_3504_, lean_object* v___x_3505_, size_t v_sz_3506_, size_t v_i_3507_, lean_object* v_bs_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
uint8_t v___x_3514_; 
v___x_3514_ = lean_usize_dec_lt(v_i_3507_, v_sz_3506_);
if (v___x_3514_ == 0)
{
uint8_t v_tag_3515_; 
lean_dec_ref(v___x_3504_);
v_tag_3515_ = 0;
struct lean_results_1 _res = {v_bs_3508_, v_tag_3515_};
return _res;
}
else
{
lean_object* v_v_3516_; lean_object* v_toWidgetInstance_3517_; lean_object* v_stx_3518_; lean_object* v_id_3519_; lean_object* v___x_3520_; lean_object* v_bs_x27_3521_; lean_object* v___y_3523_; lean_object* v___y_3524_; uint8_t v___x_3531_; lean_object* v_a_3533_; lean_object* v___x_3547_; 
v_v_3516_ = lean_array_uget_borrowed(v_bs_3508_, v_i_3507_);
v_toWidgetInstance_3517_ = lean_ctor_get(v_v_3516_, 0);
lean_inc_ref(v_toWidgetInstance_3517_);
v_stx_3518_ = lean_ctor_get(v_v_3516_, 1);
lean_inc(v_stx_3518_);
v_id_3519_ = lean_ctor_get(v_toWidgetInstance_3517_, 0);
v___x_3520_ = lean_unsigned_to_nat(0u);
v_bs_x27_3521_ = lean_array_uset(v_bs_3508_, v_i_3507_, v___x_3520_);
v___x_3531_ = 0;
v___x_3547_ = l_Lean_Environment_find_x3f(v___x_3505_, v_id_3519_, v___x_3531_);
if (!lean_is_scalar(v___x_3547_))
{
lean_object* v_val_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3562_; 
v_val_3548_ = lean_ctor_get(v___x_3547_, 0);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___x_3547_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3550_ = v___x_3547_;
v_isShared_3551_ = v_isSharedCheck_3562_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_val_3548_);
lean_dec(v___x_3547_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3562_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
lean_object* v___x_3552_; lean_object* v___x_3553_; uint8_t v___x_3554_; 
v___x_3552_ = l_Lean_ConstantInfo_type(v_val_3548_);
lean_dec(v_val_3548_);
v___x_3553_ = ((lean_object*)(l_Lean_Widget_instFromJsonUserWidgetDefinition_fromJson___closed__1));
v___x_3554_ = l_Lean_Expr_isConstOf(v___x_3552_, v___x_3553_);
lean_dec_ref(v___x_3552_);
if (v___x_3554_ == 0)
{
lean_del_object(v___x_3550_);
goto v___jp_3545_;
}
else
{
lean_object* v___y_3555_; uint8_t v___y_3556_; 
lean_inc(v_id_3519_);
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0(v_id_3519_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_);
v___y_3555_ = _res.v0;
v___y_3556_ = _res.v1;
}
if (v___y_3556_ == 0)
{
lean_object* v_name_3557_; lean_object* v___x_3559_; 
v_name_3557_ = lean_ctor_get(v___y_3555_, 0);
lean_inc_ref(v_name_3557_);
lean_dec(v___y_3555_);
if (v_isShared_3551_ == 0)
{
lean_ctor_set(v___x_3550_, 0, v_name_3557_);
v___x_3559_ = v___x_3550_;
goto v_reusejp_3558_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v_name_3557_);
v___x_3559_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3558_;
}
v_reusejp_3558_:
{
v_a_3533_ = v___x_3559_;
goto v___jp_3532_;
}
}
else
{
uint8_t v_tag_3561_; 
lean_del_object(v___x_3550_);
lean_dec_ref(v_bs_x27_3521_);
lean_dec(v_stx_3518_);
lean_dec_ref(v_toWidgetInstance_3517_);
lean_dec_ref(v___x_3504_);
v_tag_3561_ = 1;
struct lean_results_1 _res = {v___y_3555_, v_tag_3561_};
return _res;
}
}
}
}
else
{
goto v___jp_3545_;
}
v___jp_3522_:
{
lean_object* v___x_3525_; size_t v___x_3526_; size_t v___x_3527_; lean_object* v___x_3528_; 
v___x_3525_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3525_, 0, v_toWidgetInstance_3517_);
lean_ctor_set(v___x_3525_, 1, v___y_3524_);
lean_ctor_set(v___x_3525_, 2, v___y_3523_);
v___x_3526_ = ((size_t)1ULL);
v___x_3527_ = lean_usize_add(v_i_3507_, v___x_3526_);
v___x_3528_ = lean_array_uset(v_bs_x27_3521_, v_i_3507_, v___x_3525_);
v_i_3507_ = v___x_3527_;
v_bs_3508_ = v___x_3528_;
goto _start;
}
v___jp_3532_:
{
lean_object* v___x_3534_; 
v___x_3534_ = l_Lean_Syntax_getRange_x3f(v_stx_3518_, v___x_3531_);
lean_dec(v_stx_3518_);
if (!lean_is_scalar(v___x_3534_))
{
lean_object* v_val_3536_; lean_object* v___x_3538_; uint8_t v_isShared_3539_; uint8_t v_isSharedCheck_3544_; 
v_val_3536_ = lean_ctor_get(v___x_3534_, 0);
v_isSharedCheck_3544_ = !lean_is_exclusive(v___x_3534_);
if (v_isSharedCheck_3544_ == 0)
{
v___x_3538_ = v___x_3534_;
v_isShared_3539_ = v_isSharedCheck_3544_;
goto v_resetjp_3537_;
}
else
{
lean_inc(v_val_3536_);
lean_dec(v___x_3534_);
v___x_3538_ = lean_box(0);
v_isShared_3539_ = v_isSharedCheck_3544_;
goto v_resetjp_3537_;
}
v_resetjp_3537_:
{
lean_object* v___x_3540_; lean_object* v___x_3542_; 
lean_inc_ref(v___x_3504_);
v___x_3540_ = l_Lean_Syntax_Range_toLspRange(v___x_3504_, v_val_3536_);
if (v_isShared_3539_ == 0)
{
lean_ctor_set(v___x_3538_, 0, v___x_3540_);
v___x_3542_ = v___x_3538_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3543_; 
v_reuseFailAlloc_3543_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3543_, 0, v___x_3540_);
v___x_3542_ = v_reuseFailAlloc_3543_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
v___y_3523_ = v_a_3533_;
v___y_3524_ = v___x_3542_;
goto v___jp_3522_;
}
}
}
else
{
lean_object* v___x_3535_; 
v___x_3535_ = lean_box(0);
v___y_3523_ = v_a_3533_;
v___y_3524_ = v___x_3535_;
goto v___jp_3522_;
}
}
v___jp_3545_:
{
lean_object* v___x_3546_; 
v___x_3546_ = lean_box(0);
v_a_3533_ = v___x_3546_;
goto v___jp_3532_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2___boxed(lean_object* v___x_3563_, lean_object* v___x_3564_, lean_object* v_sz_3565_, lean_object* v_i_3566_, lean_object* v_bs_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_){
_start:
{
size_t v_sz_boxed_3573_; size_t v_i_boxed_3574_; lean_object* v_res_3575_; 
v_sz_boxed_3573_ = lean_unbox_usize(v_sz_3565_);
lean_dec(v_sz_3565_);
v_i_boxed_3574_ = lean_unbox_usize(v_i_3566_);
lean_dec(v_i_3566_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2(v___x_3563_, v___x_3564_, v_sz_boxed_3573_, v_i_boxed_3574_, v_bs_3567_, v___y_3568_, v___y_3569_, v___y_3570_, v___y_3571_);
v_res_3575_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3575_, 0, _res.v0);
}
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
lean_dec(v___y_3569_);
lean_dec_ref(v___y_3568_);
lean_dec_ref(v___x_3564_);
return v_res_3575_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets___lam__0(lean_object* v_pos_3576_, lean_object* v_text_3577_, lean_object* v_val_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_){
_start:
{
lean_object* v___x_3584_; lean_object* v_env_3585_; lean_object* v___y_3586_; uint8_t v___y_3587_; 
v___x_3584_ = lean_st_ref_get(v___y_3582_);
v_env_3585_ = lean_ctor_get(v___x_3584_, 0);
lean_inc_ref(v_env_3585_);
lean_dec(v___x_3584_);
{
struct lean_results_1 _res = l_Lean_Widget_evalPanelWidgets(v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v___y_3586_ = _res.v0;
v___y_3587_ = _res.v1;
}
if (v___y_3587_ == 0)
{
size_t v_sz_3588_; size_t v___x_3589_; lean_object* v___y_3590_; uint8_t v___y_3591_; 
v_sz_3588_ = lean_array_size(v___y_3586_);
v___x_3589_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__1(v_env_3585_, v_sz_3588_, v___x_3589_, v___y_3586_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v___y_3590_ = _res.v0;
v___y_3591_ = _res.v1;
}
if (v___y_3591_ == 0)
{
lean_object* v_line_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; size_t v_sz_3595_; lean_object* v___y_3596_; uint8_t v___y_3597_; 
v_line_3592_ = lean_ctor_get(v_pos_3576_, 0);
lean_inc(v_line_3592_);
lean_dec_ref(v_pos_3576_);
lean_inc_ref(v_text_3577_);
v___x_3593_ = l_Lean_Widget_widgetInfosAt_x3f(v_text_3577_, v_val_3578_, v_line_3592_);
v___x_3594_ = lean_array_mk(v___x_3593_);
v_sz_3595_ = lean_array_size(v___x_3594_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Widget_getWidgets_spec__2(v_text_3577_, v_env_3585_, v_sz_3595_, v___x_3589_, v___x_3594_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_);
v___y_3596_ = _res.v0;
v___y_3597_ = _res.v1;
}
lean_dec_ref(v_env_3585_);
if (v___y_3597_ == 0)
{
lean_object* v___x_3598_; uint8_t v_tag_3599_; 
v___x_3598_ = l_Array_append___redArg(v___y_3590_, v___y_3596_);
lean_dec(v___y_3596_);
v_tag_3599_ = 0;
struct lean_results_1 _res = {v___x_3598_, v_tag_3599_};
return _res;
}
else
{
uint8_t v_tag_3600_; 
lean_dec(v___y_3590_);
v_tag_3600_ = 1;
struct lean_results_1 _res = {v___y_3596_, v_tag_3600_};
return _res;
}
}
else
{
uint8_t v_tag_3601_; 
lean_dec_ref(v_env_3585_);
lean_dec_ref(v_val_3578_);
lean_dec_ref(v_text_3577_);
lean_dec_ref(v_pos_3576_);
v_tag_3601_ = 1;
struct lean_results_1 _res = {v___y_3590_, v_tag_3601_};
return _res;
}
}
else
{
uint8_t v_tag_3602_; 
lean_dec_ref(v_env_3585_);
lean_dec_ref(v_val_3578_);
lean_dec_ref(v_text_3577_);
lean_dec_ref(v_pos_3576_);
v_tag_3602_ = 1;
struct lean_results_1 _res = {v___y_3586_, v_tag_3602_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___lam__0___boxed(lean_object* v_pos_3603_, lean_object* v_text_3604_, lean_object* v_val_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_){
_start:
{
lean_object* v_res_3611_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgets___lam__0(v_pos_3603_, v_text_3604_, v_val_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_);
v_res_3611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3611_, 0, _res.v0);
}
lean_dec(v___y_3609_);
lean_dec_ref(v___y_3608_);
lean_dec(v___y_3607_);
lean_dec_ref(v___y_3606_);
return v_res_3611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets___lam__1(lean_object* v_pos_3616_, lean_object* v_text_3617_, lean_object* v_x_3618_, lean_object* v___y_3619_){
_start:
{
if (lean_obj_tag(v_x_3618_) == 1)
{
lean_object* v_val_3624_; 
v_val_3624_ = lean_ctor_get(v_x_3618_, 0);
lean_inc(v_val_3624_);
lean_dec_ref_known(v_x_3618_, 1);
if (lean_obj_tag(v_val_3624_) == 0)
{
lean_object* v_i_3625_; 
v_i_3625_ = lean_ctor_get(v_val_3624_, 0);
if (lean_ptr_tag(v_i_3625_) == 0)
{
lean_object* v_info_3626_; lean_object* v___f_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___y_3632_; uint8_t v___y_3633_; 
v_info_3626_ = lean_ctor_get(v_i_3625_, 0);
lean_inc_ref(v_info_3626_);
v___f_3627_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgets___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3627_, 0, v_pos_3616_);
lean_closure_set(v___f_3627_, 1, v_text_3617_);
lean_closure_set(v___f_3627_, 2, v_val_3624_);
v___x_3628_ = lean_box(0);
v___x_3629_ = ((lean_object*)(l_Lean_Widget_getWidgets___lam__1___closed__1));
v___x_3630_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3630_, 0, v_info_3626_);
lean_ctor_set(v___x_3630_, 1, v___x_3628_);
lean_ctor_set(v___x_3630_, 2, v___x_3629_);
v___x_3631_ = lean_obj_once(&l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_, &l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__once, _init_l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___lam__4___closed__1_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v___x_3630_, v___x_3631_, v___f_3627_);
v___y_3632_ = _res.v0;
v___y_3633_ = _res.v1;
}
if (v___y_3633_ == 0)
{
uint8_t v_tag_3634_; 
v_tag_3634_ = 0;
struct lean_results_1 _res = {v___y_3632_, v_tag_3634_};
return _res;
}
else
{
lean_object* v___x_3635_; uint8_t v_tag_3636_; 
v___x_3635_ = l_Lean_Server_RequestError_ofIoError(v___y_3632_);
v_tag_3636_ = 1;
struct lean_results_1 _res = {v___x_3635_, v_tag_3636_};
return _res;
}
}
else
{
lean_dec_ref_known(v_val_3624_, 2);
lean_dec_ref(v_text_3617_);
lean_dec_ref(v_pos_3616_);
goto v___jp_3621_;
}
}
else
{
lean_dec(v_val_3624_);
lean_dec_ref(v_text_3617_);
lean_dec_ref(v_pos_3616_);
goto v___jp_3621_;
}
}
else
{
lean_dec(v_x_3618_);
lean_dec_ref(v_text_3617_);
lean_dec_ref(v_pos_3616_);
goto v___jp_3621_;
}
v___jp_3621_:
{
lean_object* v___x_3622_; uint8_t v_tag_3623_; 
v___x_3622_ = ((lean_object*)(l_Lean_Widget_getWidgets___lam__1___closed__0));
v_tag_3623_ = 0;
struct lean_results_1 _res = {v___x_3622_, v_tag_3623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___lam__1___boxed(lean_object* v_pos_3637_, lean_object* v_text_3638_, lean_object* v_x_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_){
_start:
{
lean_object* v_res_3642_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgets___lam__1(v_pos_3637_, v_text_3638_, v_x_3639_, v___y_3640_);
v_res_3642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3642_, 0, _res.v0);
}
lean_dec_ref(v___y_3640_);
return v_res_3642_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Widget_getWidgets(lean_object* v_pos_3643_, lean_object* v_a_3644_){
_start:
{
lean_object* v___y_3646_; uint8_t v___y_3647_; lean_object* v_toEditableDocumentCore_3648_; lean_object* v_meta_3649_; lean_object* v_initSnap_3650_; lean_object* v_text_3651_; lean_object* v___f_3652_; lean_object* v___x_3653_; uint8_t v___x_3654_; lean_object* v___x_3655_; 
{
struct lean_results_1 _res = l_Lean_Server_RequestM_readDoc___at___00Lean_Widget_getWidgetSource_spec__0(v_a_3644_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
v_toEditableDocumentCore_3648_ = lean_ctor_get(v___y_3646_, 0);
lean_inc_ref(v_toEditableDocumentCore_3648_);
lean_dec(v___y_3646_);
v_meta_3649_ = lean_ctor_get(v_toEditableDocumentCore_3648_, 0);
lean_inc_ref(v_meta_3649_);
v_initSnap_3650_ = lean_ctor_get(v_toEditableDocumentCore_3648_, 1);
lean_inc_ref(v_initSnap_3650_);
lean_dec_ref(v_toEditableDocumentCore_3648_);
v_text_3651_ = lean_ctor_get(v_meta_3649_, 3);
lean_inc_ref_n(v_text_3651_, 2);
lean_dec_ref(v_meta_3649_);
lean_inc_ref(v_pos_3643_);
v___f_3652_ = lean_alloc_closure((void*)(l_Lean_Widget_getWidgets___lam__1___boxed), 5, 2);
lean_closure_set(v___f_3652_, 0, v_pos_3643_);
lean_closure_set(v___f_3652_, 1, v_text_3651_);
v___x_3653_ = l_Lean_FileMap_lspPosToUtf8Pos(v_text_3651_, v_pos_3643_);
v___x_3654_ = 1;
v___x_3655_ = l_Lean_Language_Lean_findInfoTreeAtPos(v_initSnap_3650_, v_text_3651_, v___x_3653_, v___x_3654_);
return l_Lean_Server_RequestM_mapTaskCostly___redArg(v___x_3655_, v___f_3652_, v_a_3644_);
}
}
LEAN_EXPORT lean_object* l_Lean_Widget_getWidgets___boxed(lean_object* v_pos_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_){
_start:
{
lean_object* v_res_3661_; 
{
struct lean_results_1 _res = l_Lean_Widget_getWidgets(v_pos_3658_, v_a_3659_);
v_res_3661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3661_, 0, _res.v0);
}
lean_dec_ref(v_a_3659_);
return v_res_3661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0(lean_object* v_00_u03b1_3662_, lean_object* v_x_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_){
_start:
{
return l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___redArg(v_x_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_);
}
}
LEAN_EXPORT lean_object* l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0___boxed(lean_object* v_00_u03b1_3671_, lean_object* v_x_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_){
_start:
{
lean_object* v_res_3678_; 
{
struct lean_results_1 _res = l_Lean_ofExcept___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_evalUserWidgetDefinitionUnsafe___at___00Lean_Widget_getWidgets_spec__0_spec__0(v_00_u03b1_3671_, v_x_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_);
v_res_3678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3678_, 0, _res.v0);
}
lean_dec(v___y_3676_);
lean_dec_ref(v___y_3675_);
lean_dec(v___y_3674_);
lean_dec_ref(v___y_3673_);
return v_res_3678_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2(lean_object* v_val_3679_, lean_object* v___f_3680_, lean_object* v_x_3681_, lean_object* v___y_3682_){
_start:
{
if (lean_ptr_tag(v_x_3681_) == 0)
{
lean_object* v_a_3684_; uint8_t v_tag_3685_; 
lean_dec_ref(v___f_3680_);
v_a_3684_ = lean_ctor_get(v_x_3681_, 0);
lean_inc(v_a_3684_);
lean_dec_ref_known(v_x_3681_, 1);
v_tag_3685_ = 1;
struct lean_results_1 _res = {v_a_3684_, v_tag_3685_};
return _res;
}
else
{
lean_object* v_a_3686_; lean_object* v___x_3687_; lean_object* v_objects_3688_; lean_object* v_expireTime_3689_; lean_object* v___f_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; lean_object* v_fst_3693_; lean_object* v_snd_3694_; lean_object* v___x_3695_; uint8_t v_tag_3696_; 
v_a_3686_ = lean_ctor_get(v_x_3681_, 0);
lean_inc(v_a_3686_);
lean_dec_ref_known(v_x_3681_, 1);
v___x_3687_ = lean_st_ref_take(v_val_3679_);
v_objects_3688_ = lean_ctor_get(v___x_3687_, 0);
lean_inc_ref(v_objects_3688_);
v_expireTime_3689_ = lean_ctor_get(v___x_3687_, 1);
lean_inc(v_expireTime_3689_);
lean_dec(v___x_3687_);
v___f_3690_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__1), 2, 1);
lean_closure_set(v___f_3690_, 0, v_expireTime_3689_);
v___x_3691_ = l_Lean_Widget_instRpcEncodableGetWidgetsResponse_enc_00___x40_Lean_Widget_UserWidget_577854155____hygCtx___hyg_1_(v_a_3686_, v_objects_3688_);
v___x_3692_ = l_Prod_map___redArg(v___f_3680_, v___f_3690_, v___x_3691_);
v_fst_3693_ = lean_ctor_get(v___x_3692_, 0);
lean_inc(v_fst_3693_);
v_snd_3694_ = lean_ctor_get(v___x_3692_, 1);
lean_inc(v_snd_3694_);
lean_dec_ref(v___x_3692_);
v___x_3695_ = lean_st_ref_put(v_val_3679_, v_snd_3694_);
v_tag_3696_ = 0;
struct lean_results_1 _res = {v_fst_3693_, v_tag_3696_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2___boxed(lean_object* v_val_3697_, lean_object* v___f_3698_, lean_object* v_x_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_){
_start:
{
lean_object* v_res_3702_; 
{
struct lean_results_1 _res = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2(v_val_3697_, v___f_3698_, v_x_3699_, v___y_3700_);
v_res_3702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3702_, 0, _res.v0);
}
lean_dec_ref(v___y_3700_);
lean_dec(v_val_3697_);
return v_res_3702_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0(lean_object* v___f_3703_, lean_object* v_method_3704_, lean_object* v_handler_3705_, uint64_t v_seshId_3706_, lean_object* v_j_3707_, lean_object* v___y_3708_){
_start:
{
lean_object* v_rpcSessions_3710_; lean_object* v___x_3711_; 
v_rpcSessions_3710_ = lean_ctor_get(v___y_3708_, 0);
v___x_3711_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2__spec__2___redArg(v_rpcSessions_3710_, v_seshId_3706_);
if (lean_obj_tag(v___x_3711_) == 1)
{
lean_object* v_val_3712_; lean_object* v___f_3713_; lean_object* v___x_3714_; lean_object* v___y_3715_; uint8_t v___y_3716_; 
v_val_3712_ = lean_ctor_get(v___x_3711_, 0);
lean_inc_n(v_val_3712_, 2);
lean_dec_ref_known(v___x_3711_, 1);
v___f_3713_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__2___boxed), 5, 2);
lean_closure_set(v___f_3713_, 0, v_val_3712_);
lean_closure_set(v___f_3713_, 1, v___f_3703_);
v___x_3714_ = lean_st_ref_get(v_val_3712_);
lean_dec(v_val_3712_);
lean_dec(v___x_3714_);
{
struct lean_results_1 _res = l_Lean_Lsp_instFromJsonPosition_fromJson(v_j_3707_);
v___y_3715_ = _res.v0;
v___y_3716_ = _res.v1;
}
if (v___y_3716_ == 0)
{
uint8_t v___x_3717_; lean_object* v___x_3718_; uint8_t v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; uint8_t v_tag_3730_; 
lean_dec_ref(v___f_3713_);
lean_dec_ref(v_handler_3705_);
v___x_3717_ = 3;
v___x_3718_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__0));
v___x_3719_ = 1;
v___x_3720_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_method_3704_, v___x_3719_);
v___x_3721_ = lean_string_append(v___x_3718_, v___x_3720_);
lean_dec_ref(v___x_3720_);
v___x_3722_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__1));
v___x_3723_ = lean_string_append(v___x_3721_, v___x_3722_);
v___x_3724_ = l_Lean_Json_compress(v_j_3707_);
v___x_3725_ = lean_string_append(v___x_3723_, v___x_3724_);
lean_dec_ref(v___x_3724_);
v___x_3726_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__2));
v___x_3727_ = lean_string_append(v___x_3725_, v___x_3726_);
v___x_3728_ = lean_string_append(v___x_3727_, v___y_3715_);
lean_dec(v___y_3715_);
v___x_3729_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3729_, 0, v___x_3728_);
lean_ctor_set_uint8(v___x_3729_, sizeof(void*)*1, v___x_3717_);
v_tag_3730_ = 1;
struct lean_results_1 _res = {v___x_3729_, v_tag_3730_};
return _res;
}
else
{
lean_object* v___x_3731_; 
lean_dec(v_j_3707_);
lean_dec(v_method_3704_);
lean_inc_ref(v___y_3708_);
v___x_3731_ = lean_apply_3(v_handler_3705_, v___y_3715_, v___y_3708_, lean_box(0));
if (lean_ptr_tag(v___x_3731_) == 0)
{
lean_object* v_a_3732_; 
v_a_3732_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_a_3732_);
lean_dec_ref_known(v___x_3731_, 1);
return l_Lean_Server_RequestM_mapTaskCheap___redArg(v_a_3732_, v___f_3713_, v___y_3708_);
}
else
{
lean_object* v_a_3735_; uint8_t v_tag_3736_; 
lean_dec_ref(v___f_3713_);
v_a_3735_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3731_, 1);
v_tag_3736_ = 1;
struct lean_results_1 _res = {v_a_3735_, v_tag_3736_};
return _res;
}
}
}
else
{
lean_object* v___x_3737_; uint8_t v_tag_3738_; 
lean_dec(v___x_3711_);
lean_dec(v_j_3707_);
lean_dec_ref(v_handler_3705_);
lean_dec(v_method_3704_);
lean_dec_ref(v___f_3703_);
v___x_3737_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___lam__3___closed__4));
v_tag_3738_ = 1;
struct lean_results_1 _res = {v___x_3737_, v_tag_3738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0___boxed(lean_object* v___f_3739_, lean_object* v_method_3740_, lean_object* v_handler_3741_, lean_object* v_seshId_3742_, lean_object* v_j_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_){
_start:
{
uint64_t v_seshId_boxed_3746_; lean_object* v_res_3747_; 
v_seshId_boxed_3746_ = lean_unbox_uint64(v_seshId_3742_);
lean_dec_ref(v_seshId_3742_);
{
struct lean_results_1 _res = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0(v___f_3739_, v_method_3740_, v_handler_3741_, v_seshId_boxed_3746_, v_j_3743_, v___y_3744_);
v_res_3747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3747_, 0, _res.v0);
}
lean_dec_ref(v___y_3744_);
return v_res_3747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_method_3748_, lean_object* v_handler_3749_){
_start:
{
lean_object* v___f_3750_; lean_object* v___f_3751_; 
v___f_3750_ = ((lean_object*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__1___closed__0));
v___f_3751_ = lean_alloc_closure((void*)(l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0___lam__0___boxed), 7, 3);
lean_closure_set(v___f_3751_, 0, v___f_3750_);
lean_closure_set(v___f_3751_, 1, v_method_3748_);
lean_closure_set(v___f_3751_, 2, v_handler_3749_);
return v___f_3751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0(lean_object* v_method_3752_, lean_object* v_handler_3753_){
_start:
{
lean_object* v___x_3755_; uint8_t v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v_errMsg_3760_; uint8_t v___x_3761_; 
v___x_3755_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__0));
v___x_3756_ = 1;
lean_inc(v_method_3752_);
v___x_3757_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_method_3752_, v___x_3756_);
v___x_3758_ = lean_string_append(v___x_3755_, v___x_3757_);
lean_dec_ref(v___x_3757_);
v___x_3759_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__1));
v_errMsg_3760_ = lean_string_append(v___x_3758_, v___x_3759_);
v___x_3761_ = l_Lean_initializing();
if (v___x_3761_ == 0)
{
lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; uint8_t v_tag_3765_; 
lean_dec_ref(v_handler_3753_);
lean_dec(v_method_3752_);
v___x_3762_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__2));
v___x_3763_ = lean_string_append(v_errMsg_3760_, v___x_3762_);
v___x_3764_ = lean_mk_io_user_error(v___x_3763_);
v_tag_3765_ = 1;
struct lean_results_1 _res = {v___x_3764_, v_tag_3765_};
return _res;
}
else
{
lean_object* v___x_3766_; lean_object* v___x_3767_; uint8_t v___x_3768_; 
v___x_3766_ = l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures;
v___x_3767_ = lean_st_ref_get(v___x_3766_);
v___x_3768_ = l_Lean_PersistentHashMap_contains___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__0___redArg(v___x_3767_, v_method_3752_);
lean_dec(v___x_3767_);
if (v___x_3768_ == 0)
{
lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; lean_object* v___x_3772_; uint8_t v_tag_3773_; 
lean_dec_ref(v_errMsg_3760_);
lean_inc(v_method_3752_);
v___x_3769_ = l_Lean_Server_wrapRpcProcedure___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0_spec__0(v_method_3752_, v_handler_3753_);
v___x_3770_ = lean_st_ref_take(v___x_3766_);
v___x_3771_ = l_Lean_PersistentHashMap_insert___at___00Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0_spec__2___redArg(v___x_3770_, v_method_3752_, v___x_3769_);
v___x_3772_ = lean_st_ref_put(v___x_3766_, v___x_3771_);
v_tag_3773_ = 0;
struct lean_results_1 _res = {v___x_3772_, v_tag_3773_};
return _res;
}
else
{
lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; uint8_t v_tag_3777_; 
lean_dec_ref(v_handler_3753_);
lean_dec(v_method_3752_);
v___x_3774_ = ((lean_object*)(l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2__spec__0___closed__3));
v___x_3775_ = lean_string_append(v_errMsg_3760_, v___x_3774_);
v___x_3776_ = lean_mk_io_user_error(v___x_3775_);
v_tag_3777_ = 1;
struct lean_results_1 _res = {v___x_3776_, v_tag_3777_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0___boxed(lean_object* v_method_3778_, lean_object* v_handler_3779_, lean_object* v_a_3780_){
_start:
{
lean_object* v_res_3781_; 
{
struct lean_results_1 _res = l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0(v_method_3778_, v_handler_3779_);
v_res_3781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3781_, 0, _res.v0);
}
return v_res_3781_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___x_3789_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__1_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_));
v___x_3790_ = ((lean_object*)(l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn___closed__2_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_));
return l_Lean_Server_registerBuiltinRpcProcedure___at___00__private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2__spec__0(v___x_3789_, v___x_3790_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2____boxed(lean_object* v_a_3793_){
_start:
{
lean_object* v_res_3794_; 
{
struct lean_results_1 _res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2_();
v_res_3794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3794_, 0, _res.v0);
}
return v_res_3794_;
}
}
lean_object* runtime_initialize_Lean_Elab_Eval(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_Rpc_RequestHandling(uint8_t builtin);
lean_object* runtime_initialize_Lean_Language_Lean_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Widget_UserWidget(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_Rpc_RequestHandling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Language_Lean_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2402277489____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef);
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_925824488____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry);
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1579414551____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Widget_widgetModuleAttrImpl = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Widget_widgetModuleAttrImpl);
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_2369312278____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_1015473889____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt);
lean_dec_ref(res);
res = l___private_Lean_Widget_UserWidget_0__Lean_Widget_initFn_00___x40_Lean_Widget_UserWidget_915949662____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Widget_UserWidget(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Eval(uint8_t builtin);
lean_object* initialize_Lean_Server_Rpc_RequestHandling(uint8_t builtin);
lean_object* initialize_Lean_Language_Lean_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Widget_UserWidget(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Eval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_Rpc_RequestHandling(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Language_Lean_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Widget_UserWidget(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Widget_UserWidget(builtin);
}
#ifdef __cplusplus
}
#endif
