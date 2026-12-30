// Lean compiler output
// Module: Lean.Elab.InfoTree.Main
// Imports: public import Lean.Elab.InfoTree.Basic public import Lean.Meta.PPGoal public import Lean.ReservedNameAction import Init.Data.Format.Macro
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_ppGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_quote(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getHeadInfo(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Syntax_getTailInfo(lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_ppExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_dbg_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
extern lean_object* l_Lean_instInhabitedFileMap_default;
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_LocalContext_empty;
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_ppTerm(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instBEqMVarId_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_instHashableMVarId_hash___boxed(lean_object*);
lean_object* l_Lean_mkConstWithLevelParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_Lean_Core_getMaxHeartbeats(lean_object*);
extern lean_object* l_Lean_firstFrontendMacroScope;
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_io_get_num_heartbeats();
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_toString(lean_object*);
struct lean_results_1 l_Lean_InternalExceptionId_getName(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_maxRecDepth;
extern lean_object* l_Lean_inheritedTraceOptions;
struct lean_results_1 l_Lean_realizeGlobalConstNoOverload(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_substitute(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_mapM___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Elab_CompletionInfo_stx(lean_object*);
lean_object* l_Lean_Json_pretty(lean_object*, lean_object*);
lean_object* l___private_Init_Dynamic_0__Dynamic_typeNameImpl(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Syntax_getNumArgs(lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Elab_instReprDocElabKind_repr(uint8_t, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Info_updateContext_x3f(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toList___redArg(lean_object*);
lean_object* l_Std_Format_nestD(lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_realizeGlobalConst(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_realizeGlobalName(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_instInhabitedInfoTree_default;
lean_object* lean_array_to_list(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_CustomInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[CustomInfo("};
static const lean_object* l_Lean_Elab_CustomInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_CustomInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_CustomInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CustomInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_CustomInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_CustomInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_CustomInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ")]"};
static const lean_object* l_Lean_Elab_CustomInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_CustomInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_CustomInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CustomInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_CustomInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_CustomInfo_format___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_CustomInfo_format(lean_object*);
static const lean_closure_object l_Lean_Elab_instToFormatCustomInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_CustomInfo_format, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_instToFormatCustomInfo___closed__0 = (const lean_object*)&l_Lean_Elab_instToFormatCustomInfo___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_instToFormatCustomInfo = (const lean_object*)&l_Lean_Elab_instToFormatCustomInfo___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "<InfoTree>"};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3;
static const lean_ctor_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10;
static const lean_array_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14;
static const lean_string_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "internal exception "};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__15 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__15_value;
static const lean_string_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "internal exception #"};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__16 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__16_value;
static const lean_string_object l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " (unknown)"};
static const lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__17 = (const lean_object*)&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__17_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runCoreM___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runCoreM(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runCoreM___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___boxed(lean_object*);
static const lean_ctor_object l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2;
static const lean_array_object l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__3_value;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11;
static lean_once_cell_t l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_toPPContext(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_toPPContext___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppSyntax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟨"};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__1_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__2 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__2_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__3 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__3_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "⟩"};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__4 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__4_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__5 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__5_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "†"};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__6 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__6_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__7 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__7_value;
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "†!"};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__8 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__8_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__9 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " @ "};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__0 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__0_value)}};
static const lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1 = (const lean_object*)&l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_runMetaM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_runMetaM(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_runMetaM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_TermInfo_format___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "[Term] "};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_TermInfo_format___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__3_value;
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__4 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__4_value;
static const lean_ctor_object l_Lean_Elab_TermInfo_format___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__4_value)}};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__5 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__5_value;
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__6 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__6_value;
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "(isBinder := true) "};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__7 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__7_value;
static const lean_string_object l_Lean_Elab_TermInfo_format___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "<failed-to-infer-type>"};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__8 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__8_value;
static const lean_ctor_object l_Lean_Elab_TermInfo_format___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__8_value)}};
static const lean_object* l_Lean_Elab_TermInfo_format___lam__0___closed__9 = (const lean_object*)&l_Lean_Elab_TermInfo_format___lam__0___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_format___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_format___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_PartialTermInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "[PartialTerm] @ "};
static const lean_object* l_Lean_Elab_PartialTermInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_PartialTermInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_PartialTermInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_PartialTermInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_PartialTermInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_PartialTermInfo_format___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_PartialTermInfo_format(lean_object*, lean_object*);
static const lean_string_object l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__0 = (const lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__0_value;
static const lean_ctor_object l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__0_value)}};
static const lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1 = (const lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1_value;
static const lean_string_object l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__2 = (const lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__2_value;
static const lean_ctor_object l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__2_value)}};
static const lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__3 = (const lean_object*)&l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0(lean_object*);
static const lean_string_object l_Lean_Elab_CompletionInfo_format___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "[Completion-Id] "};
static const lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_CompletionInfo_format___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_CompletionInfo_format___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_CompletionInfo_format___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CompletionInfo_format___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_CompletionInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "[Completion-Dot] "};
static const lean_object* l_Lean_Elab_CompletionInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_CompletionInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_CompletionInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_CompletionInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "[Completion] "};
static const lean_object* l_Lean_Elab_CompletionInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_CompletionInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_CompletionInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_CompletionInfo_format___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CompletionInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CompletionInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_CommandInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[Command] @ "};
static const lean_object* l_Lean_Elab_CommandInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_CommandInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_CommandInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_CommandInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_CommandInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_CommandInfo_format___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_OptionInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "[Option] "};
static const lean_object* l_Lean_Elab_OptionInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_OptionInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_OptionInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_OptionInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_OptionInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_OptionInfo_format___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OptionInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_OptionInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ErrorNameInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[ErrorName] "};
static const lean_object* l_Lean_Elab_ErrorNameInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_ErrorNameInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ErrorNameInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ErrorNameInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_ErrorNameInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_ErrorNameInfo_format___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ErrorNameInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ErrorNameInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_FieldInfo_format___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "[Field] "};
static const lean_object* l_Lean_Elab_FieldInfo_format___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_FieldInfo_format___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_FieldInfo_format___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__1_value;
static const lean_string_object l_Lean_Elab_FieldInfo_format___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* l_Lean_Elab_FieldInfo_format___lam__0___closed__2 = (const lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Elab_FieldInfo_format___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__2_value)}};
static const lean_object* l_Lean_Elab_FieldInfo_format___lam__0___closed__3 = (const lean_object*)&l_Lean_Elab_FieldInfo_format___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FieldInfo_format___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FieldInfo_format___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FieldInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FieldInfo_format___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__0_value)}};
static const lean_object* l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppGoals___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppGoals___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ContextInfo_ppGoals___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__0;
static lean_once_cell_t l_Lean_Elab_ContextInfo_ppGoals___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__1;
static lean_once_cell_t l_Lean_Elab_ContextInfo_ppGoals___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__2;
static lean_once_cell_t l_Lean_Elab_ContextInfo_ppGoals___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__3;
static const lean_string_object l_Lean_Elab_ContextInfo_ppGoals___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "no goals"};
static const lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__4 = (const lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ContextInfo_ppGoals___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___closed__4_value)}};
static const lean_object* l_Lean_Elab_ContextInfo_ppGoals___closed__5 = (const lean_object*)&l_Lean_Elab_ContextInfo_ppGoals___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppGoals(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppGoals___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_TacticInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[Tactic] @ "};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_TacticInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TacticInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_TacticInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\nbefore "};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_TacticInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TacticInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__3_value;
static const lean_string_object l_Lean_Elab_TacticInfo_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "\nafter "};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__4 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__4_value;
static const lean_ctor_object l_Lean_Elab_TacticInfo_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_TacticInfo_format___closed__4_value)}};
static const lean_object* l_Lean_Elab_TacticInfo_format___closed__5 = (const lean_object*)&l_Lean_Elab_TacticInfo_format___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TacticInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_TacticInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_MacroExpansionInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "[MacroExpansion]\n"};
static const lean_object* l_Lean_Elab_MacroExpansionInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_MacroExpansionInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_MacroExpansionInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_MacroExpansionInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "\n===>\n"};
static const lean_object* l_Lean_Elab_MacroExpansionInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_MacroExpansionInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_MacroExpansionInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_MacroExpansionInfo_format___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_MacroExpansionInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_MacroExpansionInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_UserWidgetInfo_format___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_UserWidgetInfo_format___closed__0;
static lean_once_cell_t l_Lean_Elab_UserWidgetInfo_format___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_UserWidgetInfo_format___closed__1;
static const lean_string_object l_Lean_Elab_UserWidgetInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "[UserWidget] "};
static const lean_object* l_Lean_Elab_UserWidgetInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_UserWidgetInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_UserWidgetInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_UserWidgetInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_UserWidgetInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_UserWidgetInfo_format___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_UserWidgetInfo_format(lean_object*);
static const lean_string_object l_Lean_Elab_FVarAliasInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "[FVarAlias] "};
static const lean_object* l_Lean_Elab_FVarAliasInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_FVarAliasInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_FVarAliasInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_FVarAliasInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " -> "};
static const lean_object* l_Lean_Elab_FVarAliasInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_FVarAliasInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_FVarAliasInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_FVarAliasInfo_format___closed__3_value;
LEAN_EXPORT lean_object* l_Lean_Elab_FVarAliasInfo_format(lean_object*);
static const lean_string_object l_Lean_Elab_FieldRedeclInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "[FieldRedecl] @ "};
static const lean_object* l_Lean_Elab_FieldRedeclInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_FieldRedeclInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_FieldRedeclInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_FieldRedeclInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_FieldRedeclInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_FieldRedeclInfo_format___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_FieldRedeclInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_FieldRedeclInfo_format___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_DelabTermInfo_docString_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "[Error: "};
static const lean_object* l_Lean_Elab_DelabTermInfo_docString_x3f___closed__0 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_docString_x3f___closed__0_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DelabTermInfo_docString_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_DelabTermInfo_docString_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "[DelabTerm] @ "};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_DelabTermInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "\nLocation: "};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_DelabTermInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__3_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "\nDocstring: "};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__4 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__4_value;
static const lean_ctor_object l_Lean_Elab_DelabTermInfo_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__4_value)}};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__5 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__5_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "\nExplicit: "};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__6 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__6_value;
static const lean_ctor_object l_Lean_Elab_DelabTermInfo_format___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__6_value)}};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__7 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__7_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__8 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__8_value;
static const lean_string_object l_Lean_Elab_DelabTermInfo_format___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_DelabTermInfo_format___closed__9 = (const lean_object*)&l_Lean_Elab_DelabTermInfo_format___closed__9_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DelabTermInfo_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_DelabTermInfo_format___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ChoiceInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "[Choice] @ "};
static const lean_object* l_Lean_Elab_ChoiceInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_ChoiceInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ChoiceInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ChoiceInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_ChoiceInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_ChoiceInfo_format___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ChoiceInfo_format(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "[ChoiceResolution] alternative "};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__3_value;
static const lean_string_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ("};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__4 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__4_value)}};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__5 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__5_value;
static const lean_string_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ") @ "};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__6 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__6_value;
static const lean_ctor_object l_Lean_Elab_ChoiceResolutionInfo_format___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__6_value)}};
static const lean_object* l_Lean_Elab_ChoiceResolutionInfo_format___closed__7 = (const lean_object*)&l_Lean_Elab_ChoiceResolutionInfo_format___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Elab_ChoiceResolutionInfo_format(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_DocInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "[Doc] "};
static const lean_object* l_Lean_Elab_DocInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_DocInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_DocInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DocInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_DocInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_DocInfo_format___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_DocInfo_format(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_DocElabInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "[DocElab] "};
static const lean_object* l_Lean_Elab_DocElabInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_DocElabInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_DocElabInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_DocElabInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_DocElabInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_DocElabInfo_format___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_DocElabInfo_format(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Info_format(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Info_format___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "[]"};
static const lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__0 = (const lean_object*)&l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__0_value;
static const lean_string_object l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__1 = (const lean_object*)&l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_PartialContextInfo_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "command"};
static const lean_object* l_Lean_Elab_PartialContextInfo_format___closed__0 = (const lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_PartialContextInfo_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_PartialContextInfo_format___closed__1 = (const lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__1_value;
static const lean_string_object l_Lean_Elab_PartialContextInfo_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "parent["};
static const lean_object* l_Lean_Elab_PartialContextInfo_format___closed__2 = (const lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__2_value;
static const lean_string_object l_Lean_Elab_PartialContextInfo_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "autoImplicits["};
static const lean_object* l_Lean_Elab_PartialContextInfo_format___closed__3 = (const lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__3_value;
static const lean_string_object l_Lean_Elab_PartialContextInfo_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Elab_PartialContextInfo_format___closed__4 = (const lean_object*)&l_Lean_Elab_PartialContextInfo_format___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Elab_PartialContextInfo_format(lean_object*);
static const lean_string_object l_Lean_Elab_InfoTree_format___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 25, .m_data = "• <context-not-available>"};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__0 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__0_value;
static const lean_ctor_object l_Lean_Elab_InfoTree_format___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_InfoTree_format___closed__0_value)}};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__1 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__1_value;
static const lean_string_object l_Lean_Elab_InfoTree_format___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "• "};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__2 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__2_value;
static const lean_ctor_object l_Lean_Elab_InfoTree_format___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_InfoTree_format___closed__2_value)}};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__3 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__3_value;
static const lean_string_object l_Lean_Elab_InfoTree_format___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = "• \?"};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__4 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__4_value;
static const lean_ctor_object l_Lean_Elab_InfoTree_format___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_InfoTree_format___closed__4_value)}};
static const lean_object* l_Lean_Elab_InfoTree_format___closed__5 = (const lean_object*)&l_Lean_Elab_InfoTree_format___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_format(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_format___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_getResetInfoTrees___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_getResetInfoTrees___redArg___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_getResetInfoTrees___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_getResetInfoTrees___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalConstWithInfos(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalConstWithInfos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalNameWithInfos(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalNameWithInfos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_withInfoContext_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_withInfoContext_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_withInfoContext_x27___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_withInfoContext_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqMVarId_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0_value;
static const lean_closure_object l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashableMVarId_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Elab.InfoTree.Main"};
static const lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__0_value;
static const lean_string_object l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Elab.assignInfoHoleId"};
static const lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__1_value;
static const lean_string_object l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 101, .m_capacity = 101, .m_length = 100, .m_data = "assertion violation: ( __do_lift._@.Lean.Elab.InfoTree.Main.2379084842._hygCtx._hyg.19.0 ).isNone\n  "};
static const lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_withEnableInfoTree___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_withEnableInfoTree___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_withEnableInfoTree___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_withEnableInfoTree___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__0(lean_object* v_____do__lift_1_, lean_object* v_____do__lift_2_, lean_object* v_____do__lift_3_, lean_object* v_____do__lift_4_, lean_object* v_____do__lift_5_, lean_object* v_toPure_6_, lean_object* v_____do__lift_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v___x_8_ = lean_box(0);
v___x_9_ = l_Lean_instInhabitedFileMap_default;
v___x_10_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_10_, 0, v_____do__lift_1_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
lean_ctor_set(v___x_10_, 2, v___x_9_);
lean_ctor_set(v___x_10_, 3, v_____do__lift_2_);
lean_ctor_set(v___x_10_, 4, v_____do__lift_3_);
lean_ctor_set(v___x_10_, 5, v_____do__lift_4_);
lean_ctor_set(v___x_10_, 6, v_____do__lift_5_);
lean_ctor_set(v___x_10_, 7, v_____do__lift_7_);
v___x_11_ = lean_apply_2(v_toPure_6_, lean_box(0), v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__1(lean_object* v_inst_12_, lean_object* v_____do__lift_13_, lean_object* v_____do__lift_14_, lean_object* v_____do__lift_15_, lean_object* v_____do__lift_16_, lean_object* v_toPure_17_, lean_object* v_toBind_18_, lean_object* v_____do__lift_19_){
_start:
{
lean_object* v_getNGen_20_; lean_object* v___f_21_; lean_object* v___x_22_; 
v_getNGen_20_ = lean_ctor_get(v_inst_12_, 0);
lean_inc(v_getNGen_20_);
lean_dec_ref(v_inst_12_);
v___f_21_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__0), 7, 6);
lean_closure_set(v___f_21_, 0, v_____do__lift_13_);
lean_closure_set(v___f_21_, 1, v_____do__lift_14_);
lean_closure_set(v___f_21_, 2, v_____do__lift_15_);
lean_closure_set(v___f_21_, 3, v_____do__lift_16_);
lean_closure_set(v___f_21_, 4, v_____do__lift_19_);
lean_closure_set(v___f_21_, 5, v_toPure_17_);
v___x_22_ = lean_apply_4(v_toBind_18_, lean_box(0), lean_box(0), v_getNGen_20_, v___f_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__2(lean_object* v_inst_23_, lean_object* v_____do__lift_24_, lean_object* v_____do__lift_25_, lean_object* v_____do__lift_26_, lean_object* v_toPure_27_, lean_object* v_toBind_28_, lean_object* v_getOpenDecls_29_, lean_object* v_____do__lift_30_){
_start:
{
lean_object* v___f_31_; lean_object* v___x_32_; 
lean_inc(v_toBind_28_);
v___f_31_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__1), 8, 7);
lean_closure_set(v___f_31_, 0, v_inst_23_);
lean_closure_set(v___f_31_, 1, v_____do__lift_24_);
lean_closure_set(v___f_31_, 2, v_____do__lift_25_);
lean_closure_set(v___f_31_, 3, v_____do__lift_26_);
lean_closure_set(v___f_31_, 4, v_____do__lift_30_);
lean_closure_set(v___f_31_, 5, v_toPure_27_);
lean_closure_set(v___f_31_, 6, v_toBind_28_);
v___x_32_ = lean_apply_4(v_toBind_28_, lean_box(0), lean_box(0), v_getOpenDecls_29_, v___f_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__3(lean_object* v_inst_33_, lean_object* v_inst_34_, lean_object* v_____do__lift_35_, lean_object* v_____do__lift_36_, lean_object* v_toPure_37_, lean_object* v_toBind_38_, lean_object* v_____do__lift_39_){
_start:
{
lean_object* v_getCurrNamespace_40_; lean_object* v_getOpenDecls_41_; lean_object* v___f_42_; lean_object* v___x_43_; 
v_getCurrNamespace_40_ = lean_ctor_get(v_inst_33_, 0);
lean_inc(v_getCurrNamespace_40_);
v_getOpenDecls_41_ = lean_ctor_get(v_inst_33_, 1);
lean_inc(v_getOpenDecls_41_);
lean_dec_ref(v_inst_33_);
lean_inc(v_toBind_38_);
v___f_42_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__2), 8, 7);
lean_closure_set(v___f_42_, 0, v_inst_34_);
lean_closure_set(v___f_42_, 1, v_____do__lift_35_);
lean_closure_set(v___f_42_, 2, v_____do__lift_36_);
lean_closure_set(v___f_42_, 3, v_____do__lift_39_);
lean_closure_set(v___f_42_, 4, v_toPure_37_);
lean_closure_set(v___f_42_, 5, v_toBind_38_);
lean_closure_set(v___f_42_, 6, v_getOpenDecls_41_);
v___x_43_ = lean_apply_4(v_toBind_38_, lean_box(0), lean_box(0), v_getCurrNamespace_40_, v___f_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__4(lean_object* v_inst_44_, lean_object* v_inst_45_, lean_object* v_inst_46_, lean_object* v_____do__lift_47_, lean_object* v_toPure_48_, lean_object* v_toBind_49_, lean_object* v_____do__lift_50_){
_start:
{
lean_object* v_getOptions_51_; lean_object* v___f_52_; lean_object* v___x_53_; 
v_getOptions_51_ = lean_ctor_get(v_inst_44_, 0);
lean_inc(v_getOptions_51_);
lean_dec_ref(v_inst_44_);
lean_inc(v_toBind_49_);
v___f_52_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__3), 7, 6);
lean_closure_set(v___f_52_, 0, v_inst_45_);
lean_closure_set(v___f_52_, 1, v_inst_46_);
lean_closure_set(v___f_52_, 2, v_____do__lift_47_);
lean_closure_set(v___f_52_, 3, v_____do__lift_50_);
lean_closure_set(v___f_52_, 4, v_toPure_48_);
lean_closure_set(v___f_52_, 5, v_toBind_49_);
v___x_53_ = lean_apply_4(v_toBind_49_, lean_box(0), lean_box(0), v_getOptions_51_, v___f_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__5(lean_object* v_inst_54_, lean_object* v_inst_55_, lean_object* v_inst_56_, lean_object* v_inst_57_, lean_object* v_toPure_58_, lean_object* v_toBind_59_, lean_object* v_____do__lift_60_){
_start:
{
lean_object* v_getMCtx_61_; lean_object* v___f_62_; lean_object* v___x_63_; 
v_getMCtx_61_ = lean_ctor_get(v_inst_54_, 0);
lean_inc(v_getMCtx_61_);
lean_dec_ref(v_inst_54_);
lean_inc(v_toBind_59_);
v___f_62_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__4), 7, 6);
lean_closure_set(v___f_62_, 0, v_inst_55_);
lean_closure_set(v___f_62_, 1, v_inst_56_);
lean_closure_set(v___f_62_, 2, v_inst_57_);
lean_closure_set(v___f_62_, 3, v_____do__lift_60_);
lean_closure_set(v___f_62_, 4, v_toPure_58_);
lean_closure_set(v___f_62_, 5, v_toBind_59_);
v___x_63_ = lean_apply_4(v_toBind_59_, lean_box(0), lean_box(0), v_getMCtx_61_, v___f_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg(lean_object* v_inst_64_, lean_object* v_inst_65_, lean_object* v_inst_66_, lean_object* v_inst_67_, lean_object* v_inst_68_, lean_object* v_inst_69_){
_start:
{
lean_object* v_toApplicative_70_; lean_object* v_toBind_71_; lean_object* v_getEnv_72_; lean_object* v_toPure_73_; lean_object* v___f_74_; lean_object* v___x_75_; 
v_toApplicative_70_ = lean_ctor_get(v_inst_64_, 0);
lean_inc_ref(v_toApplicative_70_);
v_toBind_71_ = lean_ctor_get(v_inst_64_, 1);
lean_inc_n(v_toBind_71_, 2);
lean_dec_ref(v_inst_64_);
v_getEnv_72_ = lean_ctor_get(v_inst_65_, 0);
lean_inc(v_getEnv_72_);
lean_dec_ref(v_inst_65_);
v_toPure_73_ = lean_ctor_get(v_toApplicative_70_, 1);
lean_inc(v_toPure_73_);
lean_dec_ref(v_toApplicative_70_);
v___f_74_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg___lam__5), 7, 6);
lean_closure_set(v___f_74_, 0, v_inst_66_);
lean_closure_set(v___f_74_, 1, v_inst_67_);
lean_closure_set(v___f_74_, 2, v_inst_68_);
lean_closure_set(v___f_74_, 3, v_inst_69_);
lean_closure_set(v___f_74_, 4, v_toPure_73_);
lean_closure_set(v___f_74_, 5, v_toBind_71_);
v___x_75_ = lean_apply_4(v_toBind_71_, lean_box(0), lean_box(0), v_getEnv_72_, v___f_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_saveNoFileMap(lean_object* v_m_76_, lean_object* v_inst_77_, lean_object* v_inst_78_, lean_object* v_inst_79_, lean_object* v_inst_80_, lean_object* v_inst_81_, lean_object* v_inst_82_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg(v_inst_77_, v_inst_78_, v_inst_79_, v_inst_80_, v_inst_81_, v_inst_82_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg___lam__0(lean_object* v_ctx_84_, lean_object* v_toPure_85_, lean_object* v_____do__lift_86_){
_start:
{
lean_object* v_env_87_; lean_object* v_cmdEnv_x3f_88_; lean_object* v_mctx_89_; lean_object* v_options_90_; lean_object* v_currNamespace_91_; lean_object* v_openDecls_92_; lean_object* v_ngen_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_101_; 
v_env_87_ = lean_ctor_get(v_ctx_84_, 0);
v_cmdEnv_x3f_88_ = lean_ctor_get(v_ctx_84_, 1);
v_mctx_89_ = lean_ctor_get(v_ctx_84_, 3);
v_options_90_ = lean_ctor_get(v_ctx_84_, 4);
v_currNamespace_91_ = lean_ctor_get(v_ctx_84_, 5);
v_openDecls_92_ = lean_ctor_get(v_ctx_84_, 6);
v_ngen_93_ = lean_ctor_get(v_ctx_84_, 7);
v_isSharedCheck_101_ = !lean_is_exclusive(v_ctx_84_);
if (v_isSharedCheck_101_ == 0)
{
lean_object* v_unused_102_; 
v_unused_102_ = lean_ctor_get(v_ctx_84_, 2);
lean_dec(v_unused_102_);
v___x_95_ = v_ctx_84_;
v_isShared_96_ = v_isSharedCheck_101_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_ngen_93_);
lean_inc(v_openDecls_92_);
lean_inc(v_currNamespace_91_);
lean_inc(v_options_90_);
lean_inc(v_mctx_89_);
lean_inc(v_cmdEnv_x3f_88_);
lean_inc(v_env_87_);
lean_dec(v_ctx_84_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_101_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_98_; 
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 2, v_____do__lift_86_);
v___x_98_ = v___x_95_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v_env_87_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v_cmdEnv_x3f_88_);
lean_ctor_set(v_reuseFailAlloc_100_, 2, v_____do__lift_86_);
lean_ctor_set(v_reuseFailAlloc_100_, 3, v_mctx_89_);
lean_ctor_set(v_reuseFailAlloc_100_, 4, v_options_90_);
lean_ctor_set(v_reuseFailAlloc_100_, 5, v_currNamespace_91_);
lean_ctor_set(v_reuseFailAlloc_100_, 6, v_openDecls_92_);
lean_ctor_set(v_reuseFailAlloc_100_, 7, v_ngen_93_);
v___x_98_ = v_reuseFailAlloc_100_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
lean_object* v___x_99_; 
v___x_99_ = lean_apply_2(v_toPure_85_, lean_box(0), v___x_98_);
return v___x_99_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg___lam__1(lean_object* v_toPure_103_, lean_object* v_toBind_104_, lean_object* v_inst_105_, lean_object* v_ctx_106_){
_start:
{
lean_object* v___f_107_; lean_object* v___x_108_; 
v___f_107_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_save___redArg___lam__0), 3, 2);
lean_closure_set(v___f_107_, 0, v_ctx_106_);
lean_closure_set(v___f_107_, 1, v_toPure_103_);
v___x_108_ = lean_apply_4(v_toBind_104_, lean_box(0), lean_box(0), v_inst_105_, v___f_107_);
return v___x_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save___redArg(lean_object* v_inst_109_, lean_object* v_inst_110_, lean_object* v_inst_111_, lean_object* v_inst_112_, lean_object* v_inst_113_, lean_object* v_inst_114_, lean_object* v_inst_115_){
_start:
{
lean_object* v_toApplicative_116_; lean_object* v_toBind_117_; lean_object* v_toPure_118_; lean_object* v___x_119_; lean_object* v___f_120_; lean_object* v___x_121_; 
v_toApplicative_116_ = lean_ctor_get(v_inst_109_, 0);
v_toBind_117_ = lean_ctor_get(v_inst_109_, 1);
lean_inc_n(v_toBind_117_, 2);
v_toPure_118_ = lean_ctor_get(v_toApplicative_116_, 1);
lean_inc(v_toPure_118_);
v___x_119_ = l_Lean_Elab_CommandContextInfo_saveNoFileMap___redArg(v_inst_109_, v_inst_110_, v_inst_111_, v_inst_112_, v_inst_113_, v_inst_114_);
v___f_120_ = lean_alloc_closure((void*)(l_Lean_Elab_CommandContextInfo_save___redArg___lam__1), 4, 3);
lean_closure_set(v___f_120_, 0, v_toPure_118_);
lean_closure_set(v___f_120_, 1, v_toBind_117_);
lean_closure_set(v___f_120_, 2, v_inst_115_);
v___x_121_ = lean_apply_4(v_toBind_117_, lean_box(0), lean_box(0), v___x_119_, v___f_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandContextInfo_save(lean_object* v_m_122_, lean_object* v_inst_123_, lean_object* v_inst_124_, lean_object* v_inst_125_, lean_object* v_inst_126_, lean_object* v_inst_127_, lean_object* v_inst_128_, lean_object* v_inst_129_){
_start:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_Elab_CommandContextInfo_save___redArg(v_inst_123_, v_inst_124_, v_inst_125_, v_inst_126_, v_inst_127_, v_inst_128_, v_inst_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CustomInfo_format(lean_object* v_x_137_){
_start:
{
lean_object* v_value_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_152_; 
v_value_138_ = lean_ctor_get(v_x_137_, 1);
v_isSharedCheck_152_ = !lean_is_exclusive(v_x_137_);
if (v_isSharedCheck_152_ == 0)
{
lean_object* v_unused_153_; 
v_unused_153_ = lean_ctor_get(v_x_137_, 0);
lean_dec(v_unused_153_);
v___x_140_ = v_x_137_;
v_isShared_141_ = v_isSharedCheck_152_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_value_138_);
lean_dec(v_x_137_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_152_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_148_; 
v___x_142_ = ((lean_object*)(l_Lean_Elab_CustomInfo_format___closed__1));
v___x_143_ = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(v_value_138_);
lean_dec(v_value_138_);
v___x_144_ = 1;
v___x_145_ = l_Lean_Name_toString(v___x_143_, v___x_144_);
v___x_146_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_146_, 0, v___x_145_);
if (v_isShared_141_ == 0)
{
lean_ctor_set_tag(v___x_140_, 5);
lean_ctor_set(v___x_140_, 1, v___x_146_);
lean_ctor_set(v___x_140_, 0, v___x_142_);
v___x_148_ = v___x_140_;
goto v_reusejp_147_;
}
else
{
lean_object* v_reuseFailAlloc_151_; 
v_reuseFailAlloc_151_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_151_, 0, v___x_142_);
lean_ctor_set(v_reuseFailAlloc_151_, 1, v___x_146_);
v___x_148_ = v_reuseFailAlloc_151_;
goto v_reusejp_147_;
}
v_reusejp_147_:
{
lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_149_ = ((lean_object*)(l_Lean_Elab_CustomInfo_format___closed__3));
v___x_150_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_150_, 0, v___x_148_);
lean_ctor_set(v___x_150_, 1, v___x_149_);
return v___x_150_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0(lean_object* v_opts_156_, lean_object* v_opt_157_){
_start:
{
lean_object* v_name_158_; lean_object* v_defValue_159_; lean_object* v_map_160_; lean_object* v___x_161_; 
v_name_158_ = lean_ctor_get(v_opt_157_, 0);
v_defValue_159_ = lean_ctor_get(v_opt_157_, 1);
v_map_160_ = lean_ctor_get(v_opts_156_, 0);
v___x_161_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_160_, v_name_158_);
if (!lean_is_scalar(v___x_161_))
{
lean_object* v_val_162_; 
v_val_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc(v_val_162_);
lean_dec_ref_known(v___x_161_, 1);
if (lean_obj_tag(v_val_162_) == 3)
{
lean_object* v_v_163_; 
v_v_163_ = lean_ctor_get(v_val_162_, 0);
lean_inc(v_v_163_);
lean_dec_ref_known(v_val_162_, 1);
return v_v_163_;
}
else
{
lean_dec(v_val_162_);
lean_inc(v_defValue_159_);
return v_defValue_159_;
}
}
else
{
lean_inc(v_defValue_159_);
return v_defValue_159_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0___boxed(lean_object* v_opts_164_, lean_object* v_opt_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0(v_opts_164_, v_opt_165_);
lean_dec_ref(v_opt_165_);
lean_dec_ref(v_opts_164_);
return v_res_166_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1(void){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_168_ = l_Lean_Options_empty;
v___x_169_ = l_Lean_Core_getMaxHeartbeats(v___x_168_);
return v___x_169_;
}
}
static uint16_t _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2(void){
_start:
{
lean_object* v___x_170_; uint16_t v___x_171_; 
v___x_170_ = l_Lean_Options_empty;
v___x_171_ = l_Lean_OptionFlags_ofOptions(v___x_170_);
return v___x_171_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3(void){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v___x_173_ = l_Lean_firstFrontendMacroScope;
v___x_174_ = lean_nat_add(v___x_173_, v___x_172_);
return v___x_174_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = lean_unsigned_to_nat(32u);
v___x_180_ = lean_mk_empty_array_with_capacity(v___x_179_);
v___x_181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_181_, 0, v___x_180_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6(void){
_start:
{
size_t v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_182_ = ((size_t)5ULL);
v___x_183_ = lean_unsigned_to_nat(0u);
v___x_184_ = lean_unsigned_to_nat(32u);
v___x_185_ = lean_mk_empty_array_with_capacity(v___x_184_);
v___x_186_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__5);
v___x_187_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_187_, 0, v___x_186_);
lean_ctor_set(v___x_187_, 1, v___x_185_);
lean_ctor_set(v___x_187_, 2, v___x_183_);
lean_ctor_set(v___x_187_, 3, v___x_183_);
lean_ctor_set_usize(v___x_187_, 4, v___x_182_);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7(void){
_start:
{
lean_object* v___x_188_; uint64_t v___x_189_; lean_object* v___x_190_; 
v___x_188_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6);
v___x_189_ = 0ULL;
v___x_190_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_190_, 0, v___x_188_);
lean_ctor_set_uint64(v___x_190_, sizeof(void*)*1, v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8(void){
_start:
{
lean_object* v___x_191_; 
v___x_191_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_191_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9(void){
_start:
{
lean_object* v___x_192_; lean_object* v___x_193_; 
v___x_192_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_193_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_193_, 0, v___x_192_);
return v___x_193_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; 
v___x_194_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9);
v___x_195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_195_, 0, v___x_194_);
lean_ctor_set(v___x_195_, 1, v___x_194_);
return v___x_195_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_198_ = lean_unsigned_to_nat(0u);
v___x_199_ = l_Lean_Options_empty;
v___x_200_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__11));
v___x_201_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_201_, 0, v___x_200_);
lean_ctor_set(v___x_201_, 1, v___x_199_);
lean_ctor_set(v___x_201_, 2, v___x_200_);
lean_ctor_set(v___x_201_, 3, v___x_198_);
lean_ctor_set(v___x_201_, 4, v___x_198_);
lean_ctor_set(v___x_201_, 5, v___x_198_);
lean_ctor_set(v___x_201_, 6, v___x_200_);
lean_ctor_set(v___x_201_, 7, v___x_200_);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13(void){
_start:
{
lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_202_ = l_Lean_NameSet_empty;
v___x_203_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6);
v___x_204_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_204_, 0, v___x_203_);
lean_ctor_set(v___x_204_, 1, v___x_203_);
lean_ctor_set(v___x_204_, 2, v___x_202_);
return v___x_204_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14(void){
_start:
{
lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; lean_object* v___x_208_; 
v___x_205_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__6);
v___x_206_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__9);
v___x_207_ = 1;
v___x_208_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_208_, 0, v___x_206_);
lean_ctor_set(v___x_208_, 1, v___x_206_);
lean_ctor_set(v___x_208_, 2, v___x_205_);
lean_ctor_set_uint8(v___x_208_, sizeof(void*)*3, v___x_207_);
return v___x_208_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_212_ = l_Lean_maxRecDepth;
v___x_213_ = l_Lean_Options_empty;
v___x_214_ = l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0(v___x_213_, v___x_212_);
return v___x_214_;
}
}
static uint16_t _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19(void){
_start:
{
uint16_t v___x_215_; uint16_t v___x_216_; uint16_t v___x_217_; 
v___x_215_ = 512;
v___x_216_ = lean_uint16_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2);
v___x_217_ = lean_uint16_land(v___x_216_, v___x_215_);
return v___x_217_;
}
}
static uint8_t _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20(void){
_start:
{
uint16_t v___x_218_; uint16_t v___x_219_; uint8_t v___x_220_; 
v___x_218_ = 0;
v___x_219_ = lean_uint16_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__19);
v___x_220_ = lean_uint16_dec_eq(v___x_219_, v___x_218_);
return v___x_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runCoreM___redArg(lean_object* v_info_221_, lean_object* v_x_222_){
_start:
{
lean_object* v_a_225_; lean_object* v_toCommandContextInfo_228_; lean_object* v_env_229_; lean_object* v_options_230_; lean_object* v_currNamespace_231_; lean_object* v_openDecls_232_; lean_object* v_ngen_233_; uint8_t v___x_234_; lean_object* v_env_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint16_t v___x_245_; uint8_t v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint16_t v___y_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___y_319_; lean_object* v___y_320_; uint16_t v___y_321_; uint8_t v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; lean_object* v___y_346_; lean_object* v___y_347_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v_fileName_359_; lean_object* v_fileMap_360_; lean_object* v_currNamespace_361_; lean_object* v_openDecls_362_; lean_object* v_initHeartbeats_363_; lean_object* v_maxHeartbeats_364_; lean_object* v_quotContext_365_; lean_object* v_currMacroScope_366_; lean_object* v_cancelTk_x3f_367_; lean_object* v_inheritedTraceOptions_368_; lean_object* v_currRecDepth_369_; lean_object* v_ref_370_; uint8_t v_suppressElabErrors_371_; uint8_t v_checkDeprecated_372_; uint8_t v_isRecordingDeps_373_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___y_382_; lean_object* v_env_403_; uint8_t v___x_404_; uint8_t v___x_405_; 
v_toCommandContextInfo_228_ = lean_ctor_get(v_info_221_, 0);
lean_inc_ref(v_toCommandContextInfo_228_);
lean_dec_ref(v_info_221_);
v_env_229_ = lean_ctor_get(v_toCommandContextInfo_228_, 0);
lean_inc_ref(v_env_229_);
v_options_230_ = lean_ctor_get(v_toCommandContextInfo_228_, 4);
lean_inc_ref(v_options_230_);
v_currNamespace_231_ = lean_ctor_get(v_toCommandContextInfo_228_, 5);
lean_inc(v_currNamespace_231_);
v_openDecls_232_ = lean_ctor_get(v_toCommandContextInfo_228_, 6);
lean_inc(v_openDecls_232_);
v_ngen_233_ = lean_ctor_get(v_toCommandContextInfo_228_, 7);
lean_inc_ref(v_ngen_233_);
lean_dec_ref(v_toCommandContextInfo_228_);
v___x_234_ = 0;
v_env_235_ = l_Lean_Environment_setExporting(v_env_229_, v___x_234_);
v___x_236_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__0));
v___x_237_ = l_Lean_instInhabitedFileMap_default;
v___x_238_ = l_Lean_Options_empty;
v___x_239_ = lean_unsigned_to_nat(0u);
v___x_240_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__1);
v___x_241_ = lean_box(0);
v___x_242_ = l_Lean_firstFrontendMacroScope;
v___x_243_ = lean_box(0);
v___x_244_ = lean_box(0);
v___x_245_ = lean_uint16_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__2);
v___x_246_ = 0;
v___x_247_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__3);
v___x_248_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__4));
v___x_249_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__7);
v___x_250_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__10);
v___x_251_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__11));
v___x_252_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__12);
v___x_253_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__13);
v___x_254_ = 1;
v___x_255_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__14);
v___x_256_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_256_, 0, v_env_235_);
lean_ctor_set(v___x_256_, 1, v___x_247_);
lean_ctor_set(v___x_256_, 2, v_ngen_233_);
lean_ctor_set(v___x_256_, 3, v___x_248_);
lean_ctor_set(v___x_256_, 4, v___x_249_);
lean_ctor_set(v___x_256_, 5, v___x_250_);
lean_ctor_set(v___x_256_, 6, v___x_252_);
lean_ctor_set(v___x_256_, 7, v___x_253_);
lean_ctor_set(v___x_256_, 8, v___x_255_);
lean_ctor_set(v___x_256_, 9, v___x_251_);
v___x_257_ = lean_io_get_num_heartbeats();
v___x_258_ = lean_st_mk_ref(v___x_256_);
v___x_378_ = l_Lean_inheritedTraceOptions;
v___x_379_ = lean_st_ref_get(v___x_378_);
v___x_380_ = lean_st_ref_get(v___x_258_);
v_env_403_ = lean_ctor_get(v___x_380_, 0);
lean_inc_ref(v_env_403_);
lean_dec(v___x_380_);
v___x_404_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_403_);
lean_dec_ref(v_env_403_);
v___x_405_ = lean_uint8_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__20);
if (v___x_405_ == 0)
{
if (v___x_404_ == 0)
{
v___y_382_ = v___x_254_;
goto v___jp_381_;
}
else
{
v_fileName_359_ = v___x_236_;
v_fileMap_360_ = v___x_237_;
v_currNamespace_361_ = v_currNamespace_231_;
v_openDecls_362_ = v_openDecls_232_;
v_initHeartbeats_363_ = v___x_257_;
v_maxHeartbeats_364_ = v___x_240_;
v_quotContext_365_ = v___x_241_;
v_currMacroScope_366_ = v___x_242_;
v_cancelTk_x3f_367_ = v___x_243_;
v_inheritedTraceOptions_368_ = v___x_379_;
v_currRecDepth_369_ = v___x_239_;
v_ref_370_ = v___x_244_;
v_suppressElabErrors_371_ = v___x_234_;
v_checkDeprecated_372_ = v___x_246_;
v_isRecordingDeps_373_ = v___x_234_;
goto v___jp_358_;
}
}
else
{
if (v___x_404_ == 0)
{
v_fileName_359_ = v___x_236_;
v_fileMap_360_ = v___x_237_;
v_currNamespace_361_ = v_currNamespace_231_;
v_openDecls_362_ = v_openDecls_232_;
v_initHeartbeats_363_ = v___x_257_;
v_maxHeartbeats_364_ = v___x_240_;
v_quotContext_365_ = v___x_241_;
v_currMacroScope_366_ = v___x_242_;
v_cancelTk_x3f_367_ = v___x_243_;
v_inheritedTraceOptions_368_ = v___x_379_;
v_currRecDepth_369_ = v___x_239_;
v_ref_370_ = v___x_244_;
v_suppressElabErrors_371_ = v___x_234_;
v_checkDeprecated_372_ = v___x_246_;
v_isRecordingDeps_373_ = v___x_234_;
goto v___jp_358_;
}
else
{
v___y_382_ = v___x_234_;
goto v___jp_381_;
}
}
v___jp_224_:
{
lean_object* v___x_226_; uint8_t v_tag_227_; 
v___x_226_ = lean_mk_io_user_error(v_a_225_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
v___jp_259_:
{
lean_object* v_toCold_265_; lean_object* v_currRecDepth_266_; lean_object* v_ref_267_; uint8_t v_suppressElabErrors_268_; uint8_t v_checkDeprecated_269_; uint8_t v_isRecordingDeps_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_317_; 
v_toCold_265_ = lean_ctor_get(v___y_263_, 0);
v_currRecDepth_266_ = lean_ctor_get(v___y_263_, 1);
v_ref_267_ = lean_ctor_get(v___y_263_, 2);
v_suppressElabErrors_268_ = lean_ctor_get_uint8(v___y_263_, sizeof(void*)*3 + 2);
v_checkDeprecated_269_ = lean_ctor_get_uint8(v___y_263_, sizeof(void*)*3 + 3);
v_isRecordingDeps_270_ = lean_ctor_get_uint8(v___y_263_, sizeof(void*)*3 + 4);
v_isSharedCheck_317_ = !lean_is_exclusive(v___y_263_);
if (v_isSharedCheck_317_ == 0)
{
v___x_272_ = v___y_263_;
v_isShared_273_ = v_isSharedCheck_317_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_ref_267_);
lean_inc(v_currRecDepth_266_);
lean_inc(v_toCold_265_);
lean_dec(v___y_263_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_317_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_fileName_274_; lean_object* v_fileMap_275_; lean_object* v_currNamespace_276_; lean_object* v_openDecls_277_; lean_object* v_initHeartbeats_278_; lean_object* v_maxHeartbeats_279_; lean_object* v_quotContext_280_; lean_object* v_currMacroScope_281_; lean_object* v_cancelTk_x3f_282_; lean_object* v_inheritedTraceOptions_283_; lean_object* v___x_285_; uint8_t v_isShared_286_; uint8_t v_isSharedCheck_314_; 
v_fileName_274_ = lean_ctor_get(v_toCold_265_, 0);
v_fileMap_275_ = lean_ctor_get(v_toCold_265_, 1);
v_currNamespace_276_ = lean_ctor_get(v_toCold_265_, 4);
v_openDecls_277_ = lean_ctor_get(v_toCold_265_, 5);
v_initHeartbeats_278_ = lean_ctor_get(v_toCold_265_, 6);
v_maxHeartbeats_279_ = lean_ctor_get(v_toCold_265_, 7);
v_quotContext_280_ = lean_ctor_get(v_toCold_265_, 8);
v_currMacroScope_281_ = lean_ctor_get(v_toCold_265_, 9);
v_cancelTk_x3f_282_ = lean_ctor_get(v_toCold_265_, 10);
v_inheritedTraceOptions_283_ = lean_ctor_get(v_toCold_265_, 11);
v_isSharedCheck_314_ = !lean_is_exclusive(v_toCold_265_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; lean_object* v_unused_316_; 
v_unused_315_ = lean_ctor_get(v_toCold_265_, 3);
lean_dec(v_unused_315_);
v_unused_316_ = lean_ctor_get(v_toCold_265_, 2);
lean_dec(v_unused_316_);
v___x_285_ = v_toCold_265_;
v_isShared_286_ = v_isSharedCheck_314_;
goto v_resetjp_284_;
}
else
{
lean_inc(v_inheritedTraceOptions_283_);
lean_inc(v_cancelTk_x3f_282_);
lean_inc(v_currMacroScope_281_);
lean_inc(v_quotContext_280_);
lean_inc(v_maxHeartbeats_279_);
lean_inc(v_initHeartbeats_278_);
lean_inc(v_openDecls_277_);
lean_inc(v_currNamespace_276_);
lean_inc(v_fileMap_275_);
lean_inc(v_fileName_274_);
lean_dec(v_toCold_265_);
v___x_285_ = lean_box(0);
v_isShared_286_ = v_isSharedCheck_314_;
goto v_resetjp_284_;
}
v_resetjp_284_:
{
lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_287_ = l_Lean_Option_get___at___00Lean_Elab_ContextInfo_runCoreM_spec__0(v___y_261_, v___y_262_);
if (v_isShared_286_ == 0)
{
lean_ctor_set(v___x_285_, 3, v___x_287_);
lean_ctor_set(v___x_285_, 2, v___y_261_);
v___x_289_ = v___x_285_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_fileName_274_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_fileMap_275_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v___y_261_);
lean_ctor_set(v_reuseFailAlloc_313_, 3, v___x_287_);
lean_ctor_set(v_reuseFailAlloc_313_, 4, v_currNamespace_276_);
lean_ctor_set(v_reuseFailAlloc_313_, 5, v_openDecls_277_);
lean_ctor_set(v_reuseFailAlloc_313_, 6, v_initHeartbeats_278_);
lean_ctor_set(v_reuseFailAlloc_313_, 7, v_maxHeartbeats_279_);
lean_ctor_set(v_reuseFailAlloc_313_, 8, v_quotContext_280_);
lean_ctor_set(v_reuseFailAlloc_313_, 9, v_currMacroScope_281_);
lean_ctor_set(v_reuseFailAlloc_313_, 10, v_cancelTk_x3f_282_);
lean_ctor_set(v_reuseFailAlloc_313_, 11, v_inheritedTraceOptions_283_);
v___x_289_ = v_reuseFailAlloc_313_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
lean_object* v___x_291_; 
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 0, v___x_289_);
v___x_291_ = v___x_272_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_currRecDepth_266_);
lean_ctor_set(v_reuseFailAlloc_312_, 2, v_ref_267_);
lean_ctor_set_uint8(v_reuseFailAlloc_312_, sizeof(void*)*3 + 2, v_suppressElabErrors_268_);
lean_ctor_set_uint8(v_reuseFailAlloc_312_, sizeof(void*)*3 + 3, v_checkDeprecated_269_);
lean_ctor_set_uint8(v_reuseFailAlloc_312_, sizeof(void*)*3 + 4, v_isRecordingDeps_270_);
v___x_291_ = v_reuseFailAlloc_312_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
lean_object* v___x_292_; 
lean_ctor_set_uint16(v___x_291_, sizeof(void*)*3, v___y_260_);
v___x_292_ = lean_apply_3(v_x_222_, v___x_291_, v___y_264_, lean_box(0));
if (lean_ptr_tag(v___x_292_) == 0)
{
lean_object* v_a_293_; lean_object* v___x_294_; uint8_t v_tag_295_; 
v_a_293_ = lean_ctor_get(v___x_292_, 0);
lean_inc(v_a_293_);
lean_dec_ref_known(v___x_292_, 1);
v___x_294_ = lean_st_ref_get(v___x_258_);
lean_dec(v___x_258_);
lean_dec(v___x_294_);
v_tag_295_ = 0;
struct lean_results_1 _res = {v_a_293_, v_tag_295_};
return _res;
}
else
{
lean_object* v_a_296_; 
lean_dec(v___x_258_);
v_a_296_ = lean_ctor_get(v___x_292_, 0);
lean_inc(v_a_296_);
lean_dec_ref_known(v___x_292_, 1);
if (lean_obj_tag(v_a_296_) == 0)
{
lean_object* v_msg_297_; lean_object* v___x_298_; lean_object* v___x_299_; uint8_t v_tag_300_; 
v_msg_297_ = lean_ctor_get(v_a_296_, 1);
lean_inc_ref(v_msg_297_);
lean_dec_ref_known(v_a_296_, 2);
v___x_298_ = l_Lean_MessageData_toString(v_msg_297_);
v___x_299_ = lean_mk_io_user_error(v___x_298_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___x_299_, v_tag_300_};
return _res;
}
else
{
lean_object* v_id_301_; lean_object* v___y_302_; uint8_t v___y_303_; 
v_id_301_ = lean_ctor_get(v_a_296_, 0);
lean_inc(v_id_301_);
lean_dec_ref_known(v_a_296_, 2);
{
struct lean_results_1 _res = l_Lean_InternalExceptionId_getName(v_id_301_);
v___y_302_ = _res.v0;
v___y_303_ = _res.v1;
}
if (v___y_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec(v_id_301_);
v___x_304_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__15));
v___x_305_ = l_Lean_Name_toString(v___y_302_, v___x_254_);
v___x_306_ = lean_string_append(v___x_304_, v___x_305_);
lean_dec_ref(v___x_305_);
v_a_225_ = v___x_306_;
goto v___jp_224_;
}
else
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
lean_dec(v___y_302_);
v___x_307_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__16));
v___x_308_ = l_Nat_reprFast(v_id_301_);
lean_dec(v_id_301_);
v___x_309_ = lean_string_append(v___x_307_, v___x_308_);
lean_dec_ref(v___x_308_);
v___x_310_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__17));
v___x_311_ = lean_string_append(v___x_309_, v___x_310_);
v_a_225_ = v___x_311_;
goto v___jp_224_;
}
}
}
}
}
}
}
}
v___jp_318_:
{
lean_object* v___x_325_; lean_object* v_env_326_; lean_object* v_nextMacroScope_327_; lean_object* v_ngen_328_; lean_object* v_auxDeclNGen_329_; lean_object* v_traceState_330_; lean_object* v_recordedDeps_331_; lean_object* v_messages_332_; lean_object* v_infoState_333_; lean_object* v_snapshotTasks_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_343_; 
v___x_325_ = lean_st_ref_take(v___y_320_);
v_env_326_ = lean_ctor_get(v___x_325_, 0);
v_nextMacroScope_327_ = lean_ctor_get(v___x_325_, 1);
v_ngen_328_ = lean_ctor_get(v___x_325_, 2);
v_auxDeclNGen_329_ = lean_ctor_get(v___x_325_, 3);
v_traceState_330_ = lean_ctor_get(v___x_325_, 4);
v_recordedDeps_331_ = lean_ctor_get(v___x_325_, 6);
v_messages_332_ = lean_ctor_get(v___x_325_, 7);
v_infoState_333_ = lean_ctor_get(v___x_325_, 8);
v_snapshotTasks_334_ = lean_ctor_get(v___x_325_, 9);
v_isSharedCheck_343_ = !lean_is_exclusive(v___x_325_);
if (v_isSharedCheck_343_ == 0)
{
lean_object* v_unused_344_; 
v_unused_344_ = lean_ctor_get(v___x_325_, 5);
lean_dec(v_unused_344_);
v___x_336_ = v___x_325_;
v_isShared_337_ = v_isSharedCheck_343_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_snapshotTasks_334_);
lean_inc(v_infoState_333_);
lean_inc(v_messages_332_);
lean_inc(v_recordedDeps_331_);
lean_inc(v_traceState_330_);
lean_inc(v_auxDeclNGen_329_);
lean_inc(v_ngen_328_);
lean_inc(v_nextMacroScope_327_);
lean_inc(v_env_326_);
lean_dec(v___x_325_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_343_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_338_; lean_object* v___x_340_; 
v___x_338_ = l_Lean_Kernel_enableDiag(v_env_326_, v___y_322_);
if (v_isShared_337_ == 0)
{
lean_ctor_set(v___x_336_, 5, v___x_250_);
lean_ctor_set(v___x_336_, 0, v___x_338_);
v___x_340_ = v___x_336_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_nextMacroScope_327_);
lean_ctor_set(v_reuseFailAlloc_342_, 2, v_ngen_328_);
lean_ctor_set(v_reuseFailAlloc_342_, 3, v_auxDeclNGen_329_);
lean_ctor_set(v_reuseFailAlloc_342_, 4, v_traceState_330_);
lean_ctor_set(v_reuseFailAlloc_342_, 5, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_342_, 6, v_recordedDeps_331_);
lean_ctor_set(v_reuseFailAlloc_342_, 7, v_messages_332_);
lean_ctor_set(v_reuseFailAlloc_342_, 8, v_infoState_333_);
lean_ctor_set(v_reuseFailAlloc_342_, 9, v_snapshotTasks_334_);
v___x_340_ = v_reuseFailAlloc_342_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
lean_object* v___x_341_; 
v___x_341_ = lean_st_ref_put(v___y_320_, v___x_340_);
v___y_260_ = v___y_321_;
v___y_261_ = v___y_323_;
v___y_262_ = v___y_324_;
v___y_263_ = v___y_319_;
v___y_264_ = v___y_320_;
goto v___jp_259_;
}
}
}
v___jp_345_:
{
uint16_t v___x_350_; lean_object* v___x_351_; lean_object* v_env_352_; uint8_t v___x_353_; uint16_t v___x_354_; uint16_t v___x_355_; uint16_t v___x_356_; uint8_t v___x_357_; 
v___x_350_ = l_Lean_OptionFlags_ofOptions(v___y_349_);
v___x_351_ = lean_st_ref_get(v___y_347_);
v_env_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc_ref(v_env_352_);
lean_dec(v___x_351_);
v___x_353_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_352_);
lean_dec_ref(v_env_352_);
v___x_354_ = 512;
v___x_355_ = lean_uint16_land(v___x_350_, v___x_354_);
v___x_356_ = 0;
v___x_357_ = lean_uint16_dec_eq(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
if (v___x_353_ == 0)
{
v___y_319_ = v___y_346_;
v___y_320_ = v___y_347_;
v___y_321_ = v___x_350_;
v___y_322_ = v___x_254_;
v___y_323_ = v___y_349_;
v___y_324_ = v___y_348_;
goto v___jp_318_;
}
else
{
v___y_260_ = v___x_350_;
v___y_261_ = v___y_349_;
v___y_262_ = v___y_348_;
v___y_263_ = v___y_346_;
v___y_264_ = v___y_347_;
goto v___jp_259_;
}
}
else
{
if (v___x_353_ == 0)
{
v___y_260_ = v___x_350_;
v___y_261_ = v___y_349_;
v___y_262_ = v___y_348_;
v___y_263_ = v___y_346_;
v___y_264_ = v___y_347_;
goto v___jp_259_;
}
else
{
v___y_319_ = v___y_346_;
v___y_320_ = v___y_347_;
v___y_321_ = v___x_350_;
v___y_322_ = v___x_234_;
v___y_323_ = v___y_349_;
v___y_324_ = v___y_348_;
goto v___jp_318_;
}
}
}
v___jp_358_:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_374_ = l_Lean_maxRecDepth;
v___x_375_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__18);
lean_inc(v_cancelTk_x3f_367_);
lean_inc(v_currMacroScope_366_);
lean_inc(v_quotContext_365_);
lean_inc(v_maxHeartbeats_364_);
lean_inc_ref(v_fileMap_360_);
lean_inc_ref(v_fileName_359_);
v___x_376_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_376_, 0, v_fileName_359_);
lean_ctor_set(v___x_376_, 1, v_fileMap_360_);
lean_ctor_set(v___x_376_, 2, v___x_238_);
lean_ctor_set(v___x_376_, 3, v___x_375_);
lean_ctor_set(v___x_376_, 4, v_currNamespace_361_);
lean_ctor_set(v___x_376_, 5, v_openDecls_362_);
lean_ctor_set(v___x_376_, 6, v_initHeartbeats_363_);
lean_ctor_set(v___x_376_, 7, v_maxHeartbeats_364_);
lean_ctor_set(v___x_376_, 8, v_quotContext_365_);
lean_ctor_set(v___x_376_, 9, v_currMacroScope_366_);
lean_ctor_set(v___x_376_, 10, v_cancelTk_x3f_367_);
lean_ctor_set(v___x_376_, 11, v_inheritedTraceOptions_368_);
lean_inc(v_ref_370_);
v___x_377_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_377_, 0, v___x_376_);
lean_ctor_set(v___x_377_, 1, v_currRecDepth_369_);
lean_ctor_set(v___x_377_, 2, v_ref_370_);
lean_ctor_set_uint16(v___x_377_, sizeof(void*)*3, v___x_245_);
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*3 + 2, v_suppressElabErrors_371_);
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*3 + 3, v_checkDeprecated_372_);
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*3 + 4, v_isRecordingDeps_373_);
lean_inc(v___x_258_);
v___y_346_ = v___x_377_;
v___y_347_ = v___x_258_;
v___y_348_ = v___x_374_;
v___y_349_ = v_options_230_;
goto v___jp_345_;
}
v___jp_381_:
{
lean_object* v___x_383_; lean_object* v_env_384_; lean_object* v_nextMacroScope_385_; lean_object* v_ngen_386_; lean_object* v_auxDeclNGen_387_; lean_object* v_traceState_388_; lean_object* v_recordedDeps_389_; lean_object* v_messages_390_; lean_object* v_infoState_391_; lean_object* v_snapshotTasks_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_401_; 
v___x_383_ = lean_st_ref_take(v___x_258_);
v_env_384_ = lean_ctor_get(v___x_383_, 0);
v_nextMacroScope_385_ = lean_ctor_get(v___x_383_, 1);
v_ngen_386_ = lean_ctor_get(v___x_383_, 2);
v_auxDeclNGen_387_ = lean_ctor_get(v___x_383_, 3);
v_traceState_388_ = lean_ctor_get(v___x_383_, 4);
v_recordedDeps_389_ = lean_ctor_get(v___x_383_, 6);
v_messages_390_ = lean_ctor_get(v___x_383_, 7);
v_infoState_391_ = lean_ctor_get(v___x_383_, 8);
v_snapshotTasks_392_ = lean_ctor_get(v___x_383_, 9);
v_isSharedCheck_401_ = !lean_is_exclusive(v___x_383_);
if (v_isSharedCheck_401_ == 0)
{
lean_object* v_unused_402_; 
v_unused_402_ = lean_ctor_get(v___x_383_, 5);
lean_dec(v_unused_402_);
v___x_394_ = v___x_383_;
v_isShared_395_ = v_isSharedCheck_401_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_snapshotTasks_392_);
lean_inc(v_infoState_391_);
lean_inc(v_messages_390_);
lean_inc(v_recordedDeps_389_);
lean_inc(v_traceState_388_);
lean_inc(v_auxDeclNGen_387_);
lean_inc(v_ngen_386_);
lean_inc(v_nextMacroScope_385_);
lean_inc(v_env_384_);
lean_dec(v___x_383_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_401_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_396_ = l_Lean_Kernel_enableDiag(v_env_384_, v___y_382_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 5, v___x_250_);
lean_ctor_set(v___x_394_, 0, v___x_396_);
v___x_398_ = v___x_394_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_400_; 
v_reuseFailAlloc_400_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_400_, 0, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_400_, 1, v_nextMacroScope_385_);
lean_ctor_set(v_reuseFailAlloc_400_, 2, v_ngen_386_);
lean_ctor_set(v_reuseFailAlloc_400_, 3, v_auxDeclNGen_387_);
lean_ctor_set(v_reuseFailAlloc_400_, 4, v_traceState_388_);
lean_ctor_set(v_reuseFailAlloc_400_, 5, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_400_, 6, v_recordedDeps_389_);
lean_ctor_set(v_reuseFailAlloc_400_, 7, v_messages_390_);
lean_ctor_set(v_reuseFailAlloc_400_, 8, v_infoState_391_);
lean_ctor_set(v_reuseFailAlloc_400_, 9, v_snapshotTasks_392_);
v___x_398_ = v_reuseFailAlloc_400_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; 
v___x_399_ = lean_st_ref_put(v___x_258_, v___x_398_);
v_fileName_359_ = v___x_236_;
v_fileMap_360_ = v___x_237_;
v_currNamespace_361_ = v_currNamespace_231_;
v_openDecls_362_ = v_openDecls_232_;
v_initHeartbeats_363_ = v___x_257_;
v_maxHeartbeats_364_ = v___x_240_;
v_quotContext_365_ = v___x_241_;
v_currMacroScope_366_ = v___x_242_;
v_cancelTk_x3f_367_ = v___x_243_;
v_inheritedTraceOptions_368_ = v___x_379_;
v_currRecDepth_369_ = v___x_239_;
v_ref_370_ = v___x_244_;
v_suppressElabErrors_371_ = v___x_234_;
v_checkDeprecated_372_ = v___x_246_;
v_isRecordingDeps_373_ = v___x_234_;
goto v___jp_358_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runCoreM___redArg___boxed(lean_object* v_info_406_, lean_object* v_x_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runCoreM___redArg(v_info_406_, v_x_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runCoreM(lean_object* v_00_u03b1_410_, lean_object* v_info_411_, lean_object* v_x_412_){
_start:
{
return l_Lean_Elab_ContextInfo_runCoreM___redArg(v_info_411_, v_x_412_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runCoreM___boxed(lean_object* v_00_u03b1_416_, lean_object* v_info_417_, lean_object* v_x_418_, lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runCoreM(v_00_u03b1_416_, v_info_417_, v_x_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
return v_res_420_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg(){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___closed__0);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg___boxed(lean_object* v___dummy_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg();
return v_res_426_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0(void){
_start:
{
lean_object* v___x_427_; 
v___x_427_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___redArg();
return v___x_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1(lean_object* v_00_u03b2_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0);
return v___x_429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0(lean_object* v___x_430_, lean_object* v_x_431_, lean_object* v___x_432_, lean_object* v___y_433_, lean_object* v___y_434_){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = lean_st_mk_ref(v___x_430_);
lean_inc(v___x_436_);
v___x_437_ = lean_apply_5(v_x_431_, v___x_432_, v___x_436_, v___y_433_, v___y_434_, lean_box(0));
if (lean_ptr_tag(v___x_437_) == 0)
{
lean_object* v_a_438_; lean_object* v___x_439_; lean_object* v___x_440_; uint8_t v_tag_441_; 
v_a_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_a_438_);
lean_dec_ref_known(v___x_437_, 1);
v___x_439_ = lean_st_ref_get(v___x_436_);
lean_dec(v___x_436_);
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v_a_438_);
lean_ctor_set(v___x_440_, 1, v___x_439_);
v_tag_441_ = 0;
struct lean_results_1 _res = {v___x_440_, v_tag_441_};
return _res;
}
else
{
lean_object* v_a_442_; uint8_t v_tag_443_; 
lean_dec(v___x_436_);
v_a_442_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v___x_437_, 1);
v_tag_443_ = 1;
struct lean_results_1 _res = {v_a_442_, v_tag_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0___boxed(lean_object* v___x_444_, lean_object* v_x_445_, lean_object* v___x_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0(v___x_444_, v_x_445_, v___x_446_, v___y_447_, v___y_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
return v_res_450_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
return v___x_452_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_454_; 
v___x_454_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___closed__0);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg();
return v_res_456_;
}
}
static uint64_t _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1(void){
_start:
{
lean_object* v___x_463_; uint64_t v___x_464_; 
v___x_463_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__0));
v___x_464_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_463_);
return v___x_464_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2(void){
_start:
{
uint64_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_465_ = lean_uint64_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__1);
v___x_466_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__0));
v___x_467_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_467_, 0, v___x_466_);
lean_ctor_set_uint64(v___x_467_, sizeof(void*)*1, v___x_465_);
return v___x_467_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4(void){
_start:
{
lean_object* v___x_470_; 
v___x_470_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0___redArg();
return v___x_470_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5(void){
_start:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
return v___x_474_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7(void){
_start:
{
lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_475_ = lean_unsigned_to_nat(0u);
v___x_476_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5);
v___x_477_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___x_476_);
lean_ctor_set(v___x_477_, 2, v___x_475_);
return v___x_477_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0);
v___x_479_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_479_, 0, v___x_478_);
lean_ctor_set(v___x_479_, 1, v___x_478_);
return v___x_479_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_480_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_ContextInfo_runMetaM_spec__1___closed__0);
v___x_481_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__8);
v___x_482_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__7);
v___x_483_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__6);
v___x_484_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5);
v___x_485_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4);
v___x_486_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_486_, 0, v___x_485_);
lean_ctor_set(v___x_486_, 1, v___x_484_);
lean_ctor_set(v___x_486_, 2, v___x_483_);
lean_ctor_set(v___x_486_, 3, v___x_484_);
lean_ctor_set(v___x_486_, 4, v___x_484_);
lean_ctor_set(v___x_486_, 5, v___x_484_);
lean_ctor_set(v___x_486_, 6, v___x_482_);
lean_ctor_set(v___x_486_, 7, v___x_481_);
lean_ctor_set(v___x_486_, 8, v___x_480_);
return v___x_486_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
v___x_487_ = lean_unsigned_to_nat(32u);
v___x_488_ = lean_mk_empty_array_with_capacity(v___x_487_);
v___x_489_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_489_, 0, v___x_488_);
return v___x_489_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11(void){
_start:
{
size_t v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v___x_490_ = ((size_t)5ULL);
v___x_491_ = lean_unsigned_to_nat(0u);
v___x_492_ = lean_unsigned_to_nat(32u);
v___x_493_ = lean_mk_empty_array_with_capacity(v___x_492_);
v___x_494_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__10);
v___x_495_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v___x_493_);
lean_ctor_set(v___x_495_, 2, v___x_491_);
lean_ctor_set(v___x_495_, 3, v___x_491_);
lean_ctor_set_usize(v___x_495_, 4, v___x_490_);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__5);
v___x_497_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_497_, 0, v___x_496_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
lean_ctor_set(v___x_497_, 2, v___x_496_);
lean_ctor_set(v___x_497_, 3, v___x_496_);
lean_ctor_set(v___x_497_, 4, v___x_496_);
return v___x_497_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object* v_info_498_, lean_object* v_lctx_499_, lean_object* v_x_500_){
_start:
{
lean_object* v___x_502_; uint8_t v___x_503_; uint8_t v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v_toCommandContextInfo_510_; lean_object* v_mctx_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___f_516_; lean_object* v___y_517_; uint8_t v___y_518_; 
v___x_502_ = lean_box(1);
v___x_503_ = 0;
v___x_504_ = 1;
v___x_505_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__2);
v___x_506_ = lean_unsigned_to_nat(0u);
v___x_507_ = ((lean_object*)(l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__3));
v___x_508_ = lean_box(0);
v___x_509_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_509_, 0, v___x_505_);
lean_ctor_set(v___x_509_, 1, v___x_502_);
lean_ctor_set(v___x_509_, 2, v_lctx_499_);
lean_ctor_set(v___x_509_, 3, v___x_507_);
lean_ctor_set(v___x_509_, 4, v___x_508_);
lean_ctor_set(v___x_509_, 5, v___x_506_);
lean_ctor_set(v___x_509_, 6, v___x_508_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*7, v___x_503_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*7 + 1, v___x_503_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*7 + 2, v___x_503_);
lean_ctor_set_uint8(v___x_509_, sizeof(void*)*7 + 3, v___x_504_);
v_toCommandContextInfo_510_ = lean_ctor_get(v_info_498_, 0);
v_mctx_511_ = lean_ctor_get(v_toCommandContextInfo_510_, 3);
v___x_512_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__9);
v___x_513_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__11);
v___x_514_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__12);
lean_inc_ref(v_mctx_511_);
v___x_515_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_515_, 0, v_mctx_511_);
lean_ctor_set(v___x_515_, 1, v___x_512_);
lean_ctor_set(v___x_515_, 2, v___x_502_);
lean_ctor_set(v___x_515_, 3, v___x_513_);
lean_ctor_set(v___x_515_, 4, v___x_514_);
v___f_516_ = lean_alloc_closure((void*)(l_Lean_Elab_ContextInfo_runMetaM___redArg___lam__0___boxed), 6, 3);
lean_closure_set(v___f_516_, 0, v___x_515_);
lean_closure_set(v___f_516_, 1, v_x_500_);
lean_closure_set(v___f_516_, 2, v___x_509_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runCoreM___redArg(v_info_498_, v___f_516_);
v___y_517_ = _res.v0;
v___y_518_ = _res.v1;
}
if (v___y_518_ == 0)
{
lean_object* v_fst_519_; uint8_t v_tag_520_; 
v_fst_519_ = lean_ctor_get(v___y_517_, 0);
lean_inc(v_fst_519_);
lean_dec(v___y_517_);
v_tag_520_ = 0;
struct lean_results_1 _res = {v_fst_519_, v_tag_520_};
return _res;
}
else
{
uint8_t v_tag_521_; 
v_tag_521_ = 1;
struct lean_results_1 _res = {v___y_517_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___redArg___boxed(lean_object* v_info_522_, lean_object* v_lctx_523_, lean_object* v_x_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM___redArg(v_info_522_, v_lctx_523_, v_x_524_);
v_res_526_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_526_, 0, _res.v0);
}
return v_res_526_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM(lean_object* v_00_u03b1_527_, lean_object* v_info_528_, lean_object* v_lctx_529_, lean_object* v_x_530_){
_start:
{
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_info_528_, v_lctx_529_, v_x_530_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_runMetaM___boxed(lean_object* v_00_u03b1_534_, lean_object* v_info_535_, lean_object* v_lctx_536_, lean_object* v_x_537_, lean_object* v_a_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_runMetaM(v_00_u03b1_534_, v_info_535_, v_lctx_536_, v_x_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0_spec__0(lean_object* v_00_u03b2_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0___redArg(){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0___redArg___boxed(lean_object* v___dummy_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0___redArg();
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_ContextInfo_runMetaM_spec__0(lean_object* v_00_u03b2_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4, &l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4_once, _init_l_Lean_Elab_ContextInfo_runMetaM___redArg___closed__4);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_toPPContext(lean_object* v_info_548_, lean_object* v_lctx_549_){
_start:
{
lean_object* v_toCommandContextInfo_550_; lean_object* v_env_551_; lean_object* v_mctx_552_; lean_object* v_options_553_; lean_object* v_currNamespace_554_; lean_object* v_openDecls_555_; lean_object* v___x_556_; 
v_toCommandContextInfo_550_ = lean_ctor_get(v_info_548_, 0);
v_env_551_ = lean_ctor_get(v_toCommandContextInfo_550_, 0);
v_mctx_552_ = lean_ctor_get(v_toCommandContextInfo_550_, 3);
v_options_553_ = lean_ctor_get(v_toCommandContextInfo_550_, 4);
v_currNamespace_554_ = lean_ctor_get(v_toCommandContextInfo_550_, 5);
v_openDecls_555_ = lean_ctor_get(v_toCommandContextInfo_550_, 6);
lean_inc(v_openDecls_555_);
lean_inc(v_currNamespace_554_);
lean_inc_ref(v_options_553_);
lean_inc_ref(v_mctx_552_);
lean_inc_ref(v_env_551_);
v___x_556_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_556_, 0, v_env_551_);
lean_ctor_set(v___x_556_, 1, v_mctx_552_);
lean_ctor_set(v___x_556_, 2, v_lctx_549_);
lean_ctor_set(v___x_556_, 3, v_options_553_);
lean_ctor_set(v___x_556_, 4, v_currNamespace_554_);
lean_ctor_set(v___x_556_, 5, v_openDecls_555_);
return v___x_556_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_toPPContext___boxed(lean_object* v_info_557_, lean_object* v_lctx_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_Lean_Elab_ContextInfo_toPPContext(v_info_557_, v_lctx_558_);
lean_dec_ref(v_info_557_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppSyntax(lean_object* v_info_560_, lean_object* v_lctx_561_, lean_object* v_stx_562_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; uint8_t v_tag_566_; 
v___x_564_ = l_Lean_Elab_ContextInfo_toPPContext(v_info_560_, v_lctx_561_);
v___x_565_ = l_Lean_ppTerm(v___x_564_, v_stx_562_);
v_tag_566_ = 0;
struct lean_results_1 _res = {v___x_565_, v_tag_566_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppSyntax___boxed(lean_object* v_info_567_, lean_object* v_lctx_568_, lean_object* v_stx_569_, lean_object* v_a_570_){
_start:
{
lean_object* v_res_571_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppSyntax(v_info_567_, v_lctx_568_, v_stx_569_);
v_res_571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_571_, 0, _res.v0);
}
lean_dec_ref(v_info_567_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos(lean_object* v_ctx_587_, lean_object* v_pos_588_, lean_object* v_info_589_){
_start:
{
lean_object* v_toCommandContextInfo_590_; lean_object* v_fileMap_591_; lean_object* v___x_592_; lean_object* v_line_593_; lean_object* v_column_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_617_; 
v_toCommandContextInfo_590_ = lean_ctor_get(v_ctx_587_, 0);
lean_inc_ref(v_toCommandContextInfo_590_);
lean_dec_ref(v_ctx_587_);
v_fileMap_591_ = lean_ctor_get(v_toCommandContextInfo_590_, 2);
lean_inc_ref(v_fileMap_591_);
lean_dec_ref(v_toCommandContextInfo_590_);
v___x_592_ = l_Lean_FileMap_toPosition(v_fileMap_591_, v_pos_588_);
v_line_593_ = lean_ctor_get(v___x_592_, 0);
v_column_594_ = lean_ctor_get(v___x_592_, 1);
v_isSharedCheck_617_ = !lean_is_exclusive(v___x_592_);
if (v_isSharedCheck_617_ == 0)
{
v___x_596_ = v___x_592_;
v_isShared_597_ = v_isSharedCheck_617_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_column_594_);
lean_inc(v_line_593_);
lean_dec(v___x_592_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_617_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_602_; 
v___x_598_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__1));
v___x_599_ = l_Nat_reprFast(v_line_593_);
lean_dec(v_line_593_);
v___x_600_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_600_, 0, v___x_599_);
if (v_isShared_597_ == 0)
{
lean_ctor_set_tag(v___x_596_, 5);
lean_ctor_set(v___x_596_, 1, v___x_600_);
lean_ctor_set(v___x_596_, 0, v___x_598_);
v___x_602_ = v___x_596_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_616_; 
v_reuseFailAlloc_616_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_616_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_616_, 1, v___x_600_);
v___x_602_ = v_reuseFailAlloc_616_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v_pos_609_; 
v___x_603_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__3));
v___x_604_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_604_, 0, v___x_602_);
lean_ctor_set(v___x_604_, 1, v___x_603_);
v___x_605_ = l_Nat_reprFast(v_column_594_);
lean_dec(v_column_594_);
v___x_606_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
v___x_607_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_607_, 0, v___x_604_);
lean_ctor_set(v___x_607_, 1, v___x_606_);
v___x_608_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__5));
v_pos_609_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_pos_609_, 0, v___x_607_);
lean_ctor_set(v_pos_609_, 1, v___x_608_);
switch(lean_obj_tag(v_info_589_))
{
case 0:
{
return v_pos_609_;
}
case 1:
{
uint8_t v_canonical_613_; 
v_canonical_613_ = lean_ctor_get_uint8(v_info_589_, sizeof(void*)*2);
if (v_canonical_613_ == 1)
{
lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_614_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__9));
v___x_615_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_615_, 0, v_pos_609_);
lean_ctor_set(v___x_615_, 1, v___x_614_);
return v___x_615_;
}
else
{
goto v___jp_610_;
}
}
default: 
{
goto v___jp_610_;
}
}
v___jp_610_:
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__7));
v___x_612_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_612_, 0, v_pos_609_);
lean_ctor_set(v___x_612_, 1, v___x_611_);
return v___x_612_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___boxed(lean_object* v_ctx_618_, lean_object* v_pos_619_, lean_object* v_info_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos(v_ctx_618_, v_pos_619_, v_info_620_);
lean_dec(v_info_620_);
lean_dec(v_pos_619_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(lean_object* v_ctx_625_, lean_object* v_stx_626_){
_start:
{
lean_object* v___y_628_; lean_object* v___y_629_; uint8_t v___x_637_; lean_object* v___y_639_; lean_object* v___x_642_; 
v___x_637_ = 0;
v___x_642_ = l_Lean_Syntax_getPos_x3f(v_stx_626_, v___x_637_);
if (!lean_is_scalar(v___x_642_))
{
lean_object* v_val_644_; 
v_val_644_ = lean_ctor_get(v___x_642_, 0);
lean_inc(v_val_644_);
lean_dec_ref_known(v___x_642_, 1);
v___y_639_ = v_val_644_;
goto v___jp_638_;
}
else
{
lean_object* v___x_643_; 
v___x_643_ = lean_unsigned_to_nat(0u);
v___y_639_ = v___x_643_;
goto v___jp_638_;
}
v___jp_627_:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_630_ = l_Lean_Syntax_getHeadInfo(v_stx_626_);
lean_inc_ref(v_ctx_625_);
v___x_631_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos(v_ctx_625_, v___y_628_, v___x_630_);
lean_dec(v___x_630_);
lean_dec(v___y_628_);
v___x_632_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__1));
v___x_633_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_631_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
v___x_634_ = l_Lean_Syntax_getTailInfo(v_stx_626_);
v___x_635_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos(v_ctx_625_, v___y_629_, v___x_634_);
lean_dec(v___x_634_);
lean_dec(v___y_629_);
v___x_636_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_636_, 0, v___x_633_);
lean_ctor_set(v___x_636_, 1, v___x_635_);
return v___x_636_;
}
v___jp_638_:
{
lean_object* v___x_640_; 
v___x_640_ = l_Lean_Syntax_getTailPos_x3f(v_stx_626_, v___x_637_);
if (!lean_is_scalar(v___x_640_))
{
lean_object* v_val_641_; 
v_val_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc(v_val_641_);
lean_dec_ref_known(v___x_640_, 1);
v___y_628_ = v___y_639_;
v___y_629_ = v_val_641_;
goto v___jp_627_;
}
else
{
lean_inc(v___y_639_);
v___y_628_ = v___y_639_;
v___y_629_ = v___y_639_;
goto v___jp_627_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___boxed(lean_object* v_ctx_645_, lean_object* v_stx_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_645_, v_stx_646_);
lean_dec(v_stx_646_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(lean_object* v_ctx_651_, lean_object* v_info_652_){
_start:
{
lean_object* v_elaborator_653_; lean_object* v_stx_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_669_; 
v_elaborator_653_ = lean_ctor_get(v_info_652_, 0);
v_stx_654_ = lean_ctor_get(v_info_652_, 1);
v_isSharedCheck_669_ = !lean_is_exclusive(v_info_652_);
if (v_isSharedCheck_669_ == 0)
{
v___x_656_ = v_info_652_;
v_isShared_657_ = v_isSharedCheck_669_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_stx_654_);
lean_inc(v_elaborator_653_);
lean_dec(v_info_652_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_669_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
uint8_t v___x_658_; 
v___x_658_ = l_Lean_Name_isAnonymous(v_elaborator_653_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_662_; 
v___x_659_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_651_, v_stx_654_);
lean_dec(v_stx_654_);
v___x_660_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
if (v_isShared_657_ == 0)
{
lean_ctor_set_tag(v___x_656_, 5);
lean_ctor_set(v___x_656_, 1, v___x_660_);
lean_ctor_set(v___x_656_, 0, v___x_659_);
v___x_662_ = v___x_656_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v___x_659_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v___x_660_);
v___x_662_ = v_reuseFailAlloc_667_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
uint8_t v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v___x_663_ = 1;
v___x_664_ = l_Lean_Name_toString(v_elaborator_653_, v___x_663_);
v___x_665_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_665_, 0, v___x_664_);
v___x_666_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_662_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
return v___x_666_;
}
}
else
{
lean_object* v___x_668_; 
lean_del_object(v___x_656_);
lean_dec(v_elaborator_653_);
v___x_668_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_651_, v_stx_654_);
lean_dec(v_stx_654_);
return v___x_668_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_runMetaM___redArg(lean_object* v_info_670_, lean_object* v_ctx_671_, lean_object* v_x_672_){
_start:
{
lean_object* v_lctx_674_; 
v_lctx_674_ = lean_ctor_get(v_info_670_, 1);
lean_inc_ref(v_lctx_674_);
lean_dec_ref(v_info_670_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_671_, v_lctx_674_, v_x_672_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_runMetaM___redArg___boxed(lean_object* v_info_677_, lean_object* v_ctx_678_, lean_object* v_x_679_, lean_object* v_a_680_){
_start:
{
lean_object* v_res_681_; 
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_runMetaM___redArg(v_info_677_, v_ctx_678_, v_x_679_);
v_res_681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_681_, 0, _res.v0);
}
return v_res_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_runMetaM(lean_object* v_00_u03b1_682_, lean_object* v_info_683_, lean_object* v_ctx_684_, lean_object* v_x_685_){
_start:
{
return l_Lean_Elab_TermInfo_runMetaM___redArg(v_info_683_, v_ctx_684_, v_x_685_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_runMetaM___boxed(lean_object* v_00_u03b1_689_, lean_object* v_info_690_, lean_object* v_ctx_691_, lean_object* v_x_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_runMetaM(v_00_u03b1_689_, v_info_690_, v_ctx_691_, v_x_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
return v_res_694_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_format___lam__0(lean_object* v_ctx_709_, lean_object* v_toElabInfo_710_, lean_object* v_expr_711_, uint8_t v_isBinder_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_){
_start:
{
lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v_a_733_; lean_object* v___y_743_; lean_object* v_a_744_; lean_object* v___x_748_; 
lean_inc_ref(v_expr_711_);
v___x_748_ = lean_infer_type(v_expr_711_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
if (lean_ptr_tag(v___x_748_) == 0)
{
lean_object* v_a_749_; lean_object* v___x_750_; 
v_a_749_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_a_749_);
lean_dec_ref_known(v___x_748_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_749_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___x_750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_750_, 0, _res.v0);
}
if (lean_ptr_tag(v___x_750_) == 0)
{
lean_object* v_a_751_; 
v_a_751_ = lean_ctor_get(v___x_750_, 0);
lean_inc(v_a_751_);
lean_dec_ref_known(v___x_750_, 1);
v_a_733_ = v_a_751_;
goto v___jp_732_;
}
else
{
lean_object* v_a_752_; 
v_a_752_ = lean_ctor_get(v___x_750_, 0);
lean_inc(v_a_752_);
v___y_743_ = v___x_750_;
v_a_744_ = v_a_752_;
goto v___jp_742_;
}
}
else
{
lean_object* v_a_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_760_; 
v_a_753_ = lean_ctor_get(v___x_748_, 0);
v_isSharedCheck_760_ = !lean_is_exclusive(v___x_748_);
if (v_isSharedCheck_760_ == 0)
{
v___x_755_ = v___x_748_;
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_a_753_);
lean_dec(v___x_748_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_758_; 
lean_inc(v_a_753_);
if (v_isShared_756_ == 0)
{
v___x_758_ = v___x_755_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_a_753_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
v___y_743_ = v___x_758_;
v_a_744_ = v_a_753_;
goto v___jp_742_;
}
}
}
v___jp_718_:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v_tag_731_; 
lean_inc_ref(v___y_721_);
v___x_722_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_722_, 0, v___y_721_);
v___x_723_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_723_, 0, v___y_719_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
v___x_724_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__1));
v___x_725_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_725_, 0, v___x_723_);
lean_ctor_set(v___x_725_, 1, v___x_724_);
v___x_726_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
lean_ctor_set(v___x_726_, 1, v___y_720_);
v___x_727_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_728_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_726_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
v___x_729_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_709_, v_toElabInfo_710_);
v___x_730_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_729_);
v_tag_731_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_731_};
return _res;
}
v___jp_732_:
{
lean_object* v___y_734_; uint8_t v___y_735_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_expr_711_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
if (v___y_735_ == 0)
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_736_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__3));
v___x_737_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_737_, 0, v___x_736_);
lean_ctor_set(v___x_737_, 1, v___y_734_);
v___x_738_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__5));
v___x_739_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_739_, 0, v___x_737_);
lean_ctor_set(v___x_739_, 1, v___x_738_);
if (v_isBinder_712_ == 0)
{
lean_object* v___x_740_; 
v___x_740_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__6));
v___y_719_ = v___x_739_;
v___y_720_ = v_a_733_;
v___y_721_ = v___x_740_;
goto v___jp_718_;
}
else
{
lean_object* v___x_741_; 
v___x_741_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__7));
v___y_719_ = v___x_739_;
v___y_720_ = v_a_733_;
v___y_721_ = v___x_741_;
goto v___jp_718_;
}
}
else
{
lean_dec(v_a_733_);
lean_dec_ref(v_toElabInfo_710_);
lean_dec_ref(v_ctx_709_);
struct lean_results_1 _res = {v___y_734_, v___y_735_};
return _res;
}
}
v___jp_742_:
{
uint8_t v___x_745_; 
v___x_745_ = l_Lean_Exception_isInterrupt(v_a_744_);
if (v___x_745_ == 0)
{
uint8_t v___x_746_; 
v___x_746_ = l_Lean_Exception_isRuntime(v_a_744_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; 
lean_dec_ref(v___y_743_);
v___x_747_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__9));
v_a_733_ = v___x_747_;
goto v___jp_732_;
}
else
{
lean_dec_ref(v_expr_711_);
lean_dec_ref(v_toElabInfo_710_);
lean_dec_ref(v_ctx_709_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_743_);
lean_dec_ref(v___y_743_);
return _res;
}
}
else
{
lean_dec_ref(v_a_744_);
lean_dec_ref(v_expr_711_);
lean_dec_ref(v_toElabInfo_710_);
lean_dec_ref(v_ctx_709_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_743_);
lean_dec_ref(v___y_743_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_format___lam__0___boxed(lean_object* v_ctx_761_, lean_object* v_toElabInfo_762_, lean_object* v_expr_763_, lean_object* v_isBinder_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
uint8_t v_isBinder_boxed_770_; lean_object* v_res_771_; 
v_isBinder_boxed_770_ = lean_unbox(v_isBinder_764_);
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_format___lam__0(v_ctx_761_, v_toElabInfo_762_, v_expr_763_, v_isBinder_boxed_770_, v___y_765_, v___y_766_, v___y_767_, v___y_768_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v___y_768_);
lean_dec_ref(v___y_767_);
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TermInfo_format(lean_object* v_ctx_772_, lean_object* v_info_773_){
_start:
{
lean_object* v_toElabInfo_775_; lean_object* v_expr_776_; uint8_t v_isBinder_777_; lean_object* v___x_778_; lean_object* v___f_779_; 
v_toElabInfo_775_ = lean_ctor_get(v_info_773_, 0);
v_expr_776_ = lean_ctor_get(v_info_773_, 3);
v_isBinder_777_ = lean_ctor_get_uint8(v_info_773_, sizeof(void*)*4);
v___x_778_ = lean_box(v_isBinder_777_);
lean_inc_ref(v_expr_776_);
lean_inc_ref(v_toElabInfo_775_);
lean_inc_ref(v_ctx_772_);
v___f_779_ = lean_alloc_closure((void*)(l_Lean_Elab_TermInfo_format___lam__0___boxed), 9, 4);
lean_closure_set(v___f_779_, 0, v_ctx_772_);
lean_closure_set(v___f_779_, 1, v_toElabInfo_775_);
lean_closure_set(v___f_779_, 2, v_expr_776_);
lean_closure_set(v___f_779_, 3, v___x_778_);
return l_Lean_Elab_TermInfo_runMetaM___redArg(v_info_773_, v_ctx_772_, v___f_779_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TermInfo_format___boxed(lean_object* v_ctx_782_, lean_object* v_info_783_, lean_object* v_a_784_){
_start:
{
lean_object* v_res_785_; 
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_format(v_ctx_782_, v_info_783_);
v_res_785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_785_, 0, _res.v0);
}
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialTermInfo_format(lean_object* v_ctx_789_, lean_object* v_info_790_){
_start:
{
lean_object* v_toElabInfo_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v_toElabInfo_791_ = lean_ctor_get(v_info_790_, 0);
lean_inc_ref(v_toElabInfo_791_);
lean_dec_ref(v_info_790_);
v___x_792_ = ((lean_object*)(l_Lean_Elab_PartialTermInfo_format___closed__1));
v___x_793_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_789_, v_toElabInfo_791_);
v___x_794_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_794_, 0, v___x_792_);
lean_ctor_set(v___x_794_, 1, v___x_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0(lean_object* v_x_801_){
_start:
{
if (!lean_is_scalar(v_x_801_))
{
lean_object* v_val_803_; lean_object* v___x_805_; uint8_t v_isShared_806_; uint8_t v_isSharedCheck_813_; 
v_val_803_ = lean_ctor_get(v_x_801_, 0);
v_isSharedCheck_813_ = !lean_is_exclusive(v_x_801_);
if (v_isSharedCheck_813_ == 0)
{
v___x_805_ = v_x_801_;
v_isShared_806_ = v_isSharedCheck_813_;
goto v_resetjp_804_;
}
else
{
lean_inc(v_val_803_);
lean_dec(v_x_801_);
v___x_805_ = lean_box(0);
v_isShared_806_ = v_isSharedCheck_813_;
goto v_resetjp_804_;
}
v_resetjp_804_:
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_810_; 
v___x_807_ = ((lean_object*)(l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__3));
v___x_808_ = lean_expr_dbg_to_string(v_val_803_);
lean_dec(v_val_803_);
if (v_isShared_806_ == 0)
{
lean_ctor_set_tag(v___x_805_, 3);
lean_ctor_set(v___x_805_, 0, v___x_808_);
v___x_810_ = v___x_805_;
goto v_reusejp_809_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v___x_808_);
v___x_810_ = v_reuseFailAlloc_812_;
goto v_reusejp_809_;
}
v_reusejp_809_:
{
lean_object* v___x_811_; 
v___x_811_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_811_, 0, v___x_807_);
lean_ctor_set(v___x_811_, 1, v___x_810_);
return v___x_811_;
}
}
}
else
{
lean_object* v___x_802_; 
v___x_802_ = ((lean_object*)(l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1));
return v___x_802_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CompletionInfo_format___lam__0(lean_object* v_ctx_820_, lean_object* v_lctx_821_, lean_object* v_stx_822_, lean_object* v_expectedType_x3f_823_, lean_object* v_info_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_){
_start:
{
lean_object* v___y_830_; uint8_t v___y_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v_tag_843_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppSyntax(v_ctx_820_, v_lctx_821_, v_stx_822_);
v___y_830_ = _res.v0;
v___y_831_ = _res.v1;
}
v___x_832_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___lam__0___closed__1));
v___x_833_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___y_830_);
v___x_834_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___lam__0___closed__3));
v___x_835_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_835_, 0, v___x_833_);
lean_ctor_set(v___x_835_, 1, v___x_834_);
v___x_836_ = l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0(v_expectedType_x3f_823_);
v___x_837_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_835_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_839_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = l_Lean_Elab_CompletionInfo_stx(v_info_824_);
v___x_841_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_820_, v___x_840_);
lean_dec(v___x_840_);
v___x_842_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_839_);
lean_ctor_set(v___x_842_, 1, v___x_841_);
v_tag_843_ = 0;
struct lean_results_1 _res = {v___x_842_, v_tag_843_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CompletionInfo_format___lam__0___boxed(lean_object* v_ctx_844_, lean_object* v_lctx_845_, lean_object* v_stx_846_, lean_object* v_expectedType_x3f_847_, lean_object* v_info_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l_Lean_Elab_CompletionInfo_format___lam__0(v_ctx_844_, v_lctx_845_, v_stx_846_, v_expectedType_x3f_847_, v_info_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
lean_dec(v___y_852_);
lean_dec_ref(v___y_851_);
lean_dec(v___y_850_);
lean_dec_ref(v___y_849_);
lean_dec_ref(v_info_848_);
return v_res_854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CompletionInfo_format(lean_object* v_ctx_861_, lean_object* v_info_862_){
_start:
{
switch(lean_ptr_tag(v_info_862_))
{
case 0:
{
lean_object* v_termInfo_864_; lean_object* v_expectedType_x3f_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_880_; 
v_termInfo_864_ = lean_ctor_get(v_info_862_, 0);
v_expectedType_x3f_865_ = lean_ctor_get(v_info_862_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v_info_862_);
if (v_isSharedCheck_880_ == 0)
{
v___x_867_ = v_info_862_;
v_isShared_868_ = v_isSharedCheck_880_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_expectedType_x3f_865_);
lean_inc(v_termInfo_864_);
lean_dec(v_info_862_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_880_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___y_869_; uint8_t v___y_870_; 
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_format(v_ctx_861_, v_termInfo_864_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
if (v___y_870_ == 0)
{
lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_871_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___closed__1));
if (v_isShared_868_ == 0)
{
lean_ctor_set_tag(v___x_867_, 5);
lean_ctor_set(v___x_867_, 1, v___y_869_);
lean_ctor_set(v___x_867_, 0, v___x_871_);
v___x_873_ = v___x_867_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v___y_869_);
v___x_873_ = v_reuseFailAlloc_879_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; uint8_t v_tag_878_; 
v___x_874_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___lam__0___closed__3));
v___x_875_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_875_, 0, v___x_873_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
v___x_876_ = l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0(v_expectedType_x3f_865_);
v___x_877_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_877_, 0, v___x_875_);
lean_ctor_set(v___x_877_, 1, v___x_876_);
v_tag_878_ = 0;
struct lean_results_1 _res = {v___x_877_, v_tag_878_};
return _res;
}
}
else
{
lean_del_object(v___x_867_);
lean_dec(v_expectedType_x3f_865_);
struct lean_results_1 _res = {v___y_869_, v___y_870_};
return _res;
}
}
}
case 1:
{
lean_object* v_stx_881_; lean_object* v_lctx_882_; lean_object* v_expectedType_x3f_883_; lean_object* v___f_884_; 
v_stx_881_ = lean_ctor_get(v_info_862_, 0);
lean_inc(v_stx_881_);
v_lctx_882_ = lean_ctor_get(v_info_862_, 2);
lean_inc_ref_n(v_lctx_882_, 2);
v_expectedType_x3f_883_ = lean_ctor_get(v_info_862_, 3);
lean_inc(v_expectedType_x3f_883_);
lean_inc_ref(v_ctx_861_);
v___f_884_ = lean_alloc_closure((void*)(l_Lean_Elab_CompletionInfo_format___lam__0___boxed), 10, 5);
lean_closure_set(v___f_884_, 0, v_ctx_861_);
lean_closure_set(v___f_884_, 1, v_lctx_882_);
lean_closure_set(v___f_884_, 2, v_stx_881_);
lean_closure_set(v___f_884_, 3, v_expectedType_x3f_883_);
lean_closure_set(v___f_884_, 4, v_info_862_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_861_, v_lctx_882_, v___f_884_);
}
default: 
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; uint8_t v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; uint8_t v_tag_897_; 
v___x_887_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___closed__3));
v___x_888_ = l_Lean_Elab_CompletionInfo_stx(v_info_862_);
lean_dec_ref(v_info_862_);
v___x_889_ = lean_box(0);
v___x_890_ = 0;
lean_inc(v___x_888_);
v___x_891_ = l_Lean_Syntax_formatStx(v___x_888_, v___x_889_, v___x_890_);
v___x_892_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_892_, 0, v___x_887_);
lean_ctor_set(v___x_892_, 1, v___x_891_);
v___x_893_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_894_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_892_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_861_, v___x_888_);
lean_dec(v___x_888_);
v___x_896_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_896_, v_tag_897_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CompletionInfo_format___boxed(lean_object* v_ctx_898_, lean_object* v_info_899_, lean_object* v_a_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_Lean_Elab_CompletionInfo_format(v_ctx_898_, v_info_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_CommandInfo_format(lean_object* v_ctx_905_, lean_object* v_info_906_){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v_tag_911_; 
v___x_908_ = ((lean_object*)(l_Lean_Elab_CommandInfo_format___closed__1));
v___x_909_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_905_, v_info_906_);
v___x_910_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_908_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v_tag_911_ = 0;
struct lean_results_1 _res = {v___x_910_, v_tag_911_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_CommandInfo_format___boxed(lean_object* v_ctx_912_, lean_object* v_info_913_, lean_object* v_a_914_){
_start:
{
lean_object* v_res_915_; 
{
struct lean_results_1 _res = l_Lean_Elab_CommandInfo_format(v_ctx_912_, v_info_913_);
v_res_915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_915_, 0, _res.v0);
}
return v_res_915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_OptionInfo_format(lean_object* v_ctx_919_, lean_object* v_info_920_){
_start:
{
lean_object* v_stx_922_; lean_object* v_optionName_923_; lean_object* v___x_924_; uint8_t v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; uint8_t v_tag_933_; 
v_stx_922_ = lean_ctor_get(v_info_920_, 0);
lean_inc(v_stx_922_);
v_optionName_923_ = lean_ctor_get(v_info_920_, 1);
lean_inc(v_optionName_923_);
lean_dec_ref(v_info_920_);
v___x_924_ = ((lean_object*)(l_Lean_Elab_OptionInfo_format___closed__1));
v___x_925_ = 1;
v___x_926_ = l_Lean_Name_toString(v_optionName_923_, v___x_925_);
v___x_927_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_927_, 0, v___x_926_);
v___x_928_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_928_, 0, v___x_924_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v___x_929_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_930_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_928_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v___x_931_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_919_, v_stx_922_);
lean_dec(v_stx_922_);
v___x_932_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_930_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v_tag_933_ = 0;
struct lean_results_1 _res = {v___x_932_, v_tag_933_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_OptionInfo_format___boxed(lean_object* v_ctx_934_, lean_object* v_info_935_, lean_object* v_a_936_){
_start:
{
lean_object* v_res_937_; 
{
struct lean_results_1 _res = l_Lean_Elab_OptionInfo_format(v_ctx_934_, v_info_935_);
v_res_937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_937_, 0, _res.v0);
}
return v_res_937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ErrorNameInfo_format(lean_object* v_ctx_941_, lean_object* v_info_942_){
_start:
{
lean_object* v_stx_944_; lean_object* v_errorName_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_961_; 
v_stx_944_ = lean_ctor_get(v_info_942_, 0);
v_errorName_945_ = lean_ctor_get(v_info_942_, 1);
v_isSharedCheck_961_ = !lean_is_exclusive(v_info_942_);
if (v_isSharedCheck_961_ == 0)
{
v___x_947_ = v_info_942_;
v_isShared_948_ = v_isSharedCheck_961_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_errorName_945_);
lean_inc(v_stx_944_);
lean_dec(v_info_942_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_961_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_949_; uint8_t v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
v___x_949_ = ((lean_object*)(l_Lean_Elab_ErrorNameInfo_format___closed__1));
v___x_950_ = 1;
v___x_951_ = l_Lean_Name_toString(v_errorName_945_, v___x_950_);
v___x_952_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_952_, 0, v___x_951_);
if (v_isShared_948_ == 0)
{
lean_ctor_set_tag(v___x_947_, 5);
lean_ctor_set(v___x_947_, 1, v___x_952_);
lean_ctor_set(v___x_947_, 0, v___x_949_);
v___x_954_ = v___x_947_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_960_; 
v_reuseFailAlloc_960_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_960_, 0, v___x_949_);
lean_ctor_set(v_reuseFailAlloc_960_, 1, v___x_952_);
v___x_954_ = v_reuseFailAlloc_960_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v_tag_959_; 
v___x_955_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_956_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_954_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_941_, v_stx_944_);
lean_dec(v_stx_944_);
v___x_958_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_956_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ErrorNameInfo_format___boxed(lean_object* v_ctx_962_, lean_object* v_info_963_, lean_object* v_a_964_){
_start:
{
lean_object* v_res_965_; 
{
struct lean_results_1 _res = l_Lean_Elab_ErrorNameInfo_format(v_ctx_962_, v_info_963_);
v_res_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_965_, 0, _res.v0);
}
return v_res_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FieldInfo_format___lam__0(lean_object* v_val_972_, lean_object* v_fieldName_973_, lean_object* v_ctx_974_, lean_object* v_stx_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
lean_object* v___x_981_; 
lean_inc_ref(v_val_972_);
v___x_981_ = lean_infer_type(v_val_972_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
if (lean_ptr_tag(v___x_981_) == 0)
{
lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1008_; 
v_a_982_ = lean_ctor_get(v___x_981_, 0);
v_isSharedCheck_1008_ = !lean_is_exclusive(v___x_981_);
if (v_isSharedCheck_1008_ == 0)
{
v___x_984_ = v___x_981_;
v_isShared_985_ = v_isSharedCheck_1008_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_dec(v___x_981_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1008_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___y_986_; uint8_t v___y_987_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_a_982_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_986_ = _res.v0;
v___y_987_ = _res.v1;
}
if (v___y_987_ == 0)
{
lean_object* v___y_988_; uint8_t v___y_989_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppExpr(v_val_972_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
v___y_988_ = _res.v0;
v___y_989_ = _res.v1;
}
if (v___y_989_ == 0)
{
lean_object* v___x_990_; uint8_t v___x_991_; lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_990_ = ((lean_object*)(l_Lean_Elab_FieldInfo_format___lam__0___closed__1));
v___x_991_ = 1;
v___x_992_ = l_Lean_Name_toString(v_fieldName_973_, v___x_991_);
if (v_isShared_985_ == 0)
{
lean_ctor_set_tag(v___x_984_, 3);
lean_ctor_set(v___x_984_, 0, v___x_992_);
v___x_994_ = v___x_984_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_992_);
v___x_994_ = v_reuseFailAlloc_1007_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; uint8_t v_tag_1006_; 
v___x_995_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_990_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = ((lean_object*)(l_Lean_Elab_CompletionInfo_format___lam__0___closed__3));
v___x_997_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
lean_ctor_set(v___x_998_, 1, v___y_986_);
v___x_999_ = ((lean_object*)(l_Lean_Elab_FieldInfo_format___lam__0___closed__3));
v___x_1000_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_998_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v___x_1001_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___y_988_);
v___x_1002_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_1003_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1003_, 0, v___x_1001_);
lean_ctor_set(v___x_1003_, 1, v___x_1002_);
v___x_1004_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_974_, v_stx_975_);
v___x_1005_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1003_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
v_tag_1006_ = 0;
struct lean_results_1 _res = {v___x_1005_, v_tag_1006_};
return _res;
}
}
else
{
lean_dec(v___y_986_);
lean_del_object(v___x_984_);
lean_dec_ref(v_ctx_974_);
lean_dec(v_fieldName_973_);
struct lean_results_1 _res = {v___y_988_, v___y_989_};
return _res;
}
}
else
{
lean_del_object(v___x_984_);
lean_dec_ref(v_ctx_974_);
lean_dec(v_fieldName_973_);
lean_dec_ref(v_val_972_);
struct lean_results_1 _res = {v___y_986_, v___y_987_};
return _res;
}
}
}
else
{
lean_object* v_a_1009_; uint8_t v_tag_1010_; 
lean_dec_ref(v_ctx_974_);
lean_dec(v_fieldName_973_);
lean_dec_ref(v_val_972_);
v_a_1009_ = lean_ctor_get(v___x_981_, 0);
lean_inc(v_a_1009_);
lean_dec_ref_known(v___x_981_, 1);
v_tag_1010_ = 1;
struct lean_results_1 _res = {v_a_1009_, v_tag_1010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FieldInfo_format___lam__0___boxed(lean_object* v_val_1011_, lean_object* v_fieldName_1012_, lean_object* v_ctx_1013_, lean_object* v_stx_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
lean_object* v_res_1020_; 
{
struct lean_results_1 _res = l_Lean_Elab_FieldInfo_format___lam__0(v_val_1011_, v_fieldName_1012_, v_ctx_1013_, v_stx_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1020_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v_stx_1014_);
return v_res_1020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_FieldInfo_format(lean_object* v_ctx_1021_, lean_object* v_info_1022_){
_start:
{
lean_object* v_fieldName_1024_; lean_object* v_lctx_1025_; lean_object* v_val_1026_; lean_object* v_stx_1027_; lean_object* v___f_1028_; 
v_fieldName_1024_ = lean_ctor_get(v_info_1022_, 1);
lean_inc(v_fieldName_1024_);
v_lctx_1025_ = lean_ctor_get(v_info_1022_, 2);
lean_inc_ref(v_lctx_1025_);
v_val_1026_ = lean_ctor_get(v_info_1022_, 3);
lean_inc_ref(v_val_1026_);
v_stx_1027_ = lean_ctor_get(v_info_1022_, 4);
lean_inc(v_stx_1027_);
lean_dec_ref(v_info_1022_);
lean_inc_ref(v_ctx_1021_);
v___f_1028_ = lean_alloc_closure((void*)(l_Lean_Elab_FieldInfo_format___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1028_, 0, v_val_1026_);
lean_closure_set(v___f_1028_, 1, v_fieldName_1024_);
lean_closure_set(v___f_1028_, 2, v_ctx_1021_);
lean_closure_set(v___f_1028_, 3, v_stx_1027_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_1021_, v_lctx_1025_, v___f_1028_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FieldInfo_format___boxed(lean_object* v_ctx_1031_, lean_object* v_info_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_res_1034_; 
{
struct lean_results_1 _res = l_Lean_Elab_FieldInfo_format(v_ctx_1031_, v_info_1032_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1_spec__1(lean_object* v_pre_1035_, lean_object* v_x_1036_, lean_object* v_x_1037_){
_start:
{
if (!lean_is_scalar(v_x_1037_))
{
lean_object* v_head_1038_; lean_object* v_tail_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1048_; 
v_head_1038_ = lean_ctor_get(v_x_1037_, 0);
v_tail_1039_ = lean_ctor_get(v_x_1037_, 1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_x_1037_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1041_ = v_x_1037_;
v_isShared_1042_ = v_isSharedCheck_1048_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_tail_1039_);
lean_inc(v_head_1038_);
lean_dec(v_x_1037_);
v___x_1041_ = lean_box(0);
v_isShared_1042_ = v_isSharedCheck_1048_;
goto v_resetjp_1040_;
}
v_resetjp_1040_:
{
lean_object* v___x_1044_; 
lean_inc(v_pre_1035_);
if (v_isShared_1042_ == 0)
{
lean_ctor_set_tag(v___x_1041_, 5);
lean_ctor_set(v___x_1041_, 1, v_pre_1035_);
lean_ctor_set(v___x_1041_, 0, v_x_1036_);
v___x_1044_ = v___x_1041_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_x_1036_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v_pre_1035_);
v___x_1044_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
lean_object* v___x_1045_; 
v___x_1045_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1044_);
lean_ctor_set(v___x_1045_, 1, v_head_1038_);
v_x_1036_ = v___x_1045_;
v_x_1037_ = v_tail_1039_;
goto _start;
}
}
}
else
{
lean_dec(v_pre_1035_);
return v_x_1036_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1(lean_object* v_pre_1049_, lean_object* v_x_1050_){
_start:
{
if (!lean_is_scalar(v_x_1050_))
{
lean_object* v_head_1052_; lean_object* v_tail_1053_; lean_object* v___x_1055_; uint8_t v_isShared_1056_; uint8_t v_isSharedCheck_1061_; 
v_head_1052_ = lean_ctor_get(v_x_1050_, 0);
v_tail_1053_ = lean_ctor_get(v_x_1050_, 1);
v_isSharedCheck_1061_ = !lean_is_exclusive(v_x_1050_);
if (v_isSharedCheck_1061_ == 0)
{
v___x_1055_ = v_x_1050_;
v_isShared_1056_ = v_isSharedCheck_1061_;
goto v_resetjp_1054_;
}
else
{
lean_inc(v_tail_1053_);
lean_inc(v_head_1052_);
lean_dec(v_x_1050_);
v___x_1055_ = lean_box(0);
v_isShared_1056_ = v_isSharedCheck_1061_;
goto v_resetjp_1054_;
}
v_resetjp_1054_:
{
lean_object* v___x_1058_; 
lean_inc(v_pre_1049_);
if (v_isShared_1056_ == 0)
{
lean_ctor_set_tag(v___x_1055_, 5);
lean_ctor_set(v___x_1055_, 1, v_head_1052_);
lean_ctor_set(v___x_1055_, 0, v_pre_1049_);
v___x_1058_ = v___x_1055_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_pre_1049_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_head_1052_);
v___x_1058_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
lean_object* v___x_1059_; 
v___x_1059_ = l_List_foldl___at___00Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1_spec__1(v_pre_1049_, v___x_1058_, v_tail_1053_);
return v___x_1059_;
}
}
}
else
{
lean_object* v___x_1051_; 
lean_dec(v_pre_1049_);
v___x_1051_ = lean_box(0);
return v___x_1051_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0(lean_object* v_x_1062_, lean_object* v_x_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
if (!lean_is_scalar(v_x_1062_))
{
lean_object* v_head_1071_; lean_object* v_tail_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1084_; 
v_head_1071_ = lean_ctor_get(v_x_1062_, 0);
v_tail_1072_ = lean_ctor_get(v_x_1062_, 1);
v_isSharedCheck_1084_ = !lean_is_exclusive(v_x_1062_);
if (v_isSharedCheck_1084_ == 0)
{
v___x_1074_ = v_x_1062_;
v_isShared_1075_ = v_isSharedCheck_1084_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_tail_1072_);
lean_inc(v_head_1071_);
lean_dec(v_x_1062_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1084_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___y_1076_; uint8_t v___y_1077_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppGoal(v_head_1071_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
v___y_1076_ = _res.v0;
v___y_1077_ = _res.v1;
}
lean_dec(v_head_1071_);
if (v___y_1077_ == 0)
{
lean_object* v___x_1079_; 
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 1, v_x_1063_);
lean_ctor_set(v___x_1074_, 0, v___y_1076_);
v___x_1079_ = v___x_1074_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___y_1076_);
lean_ctor_set(v_reuseFailAlloc_1082_, 1, v_x_1063_);
v___x_1079_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
v_x_1062_ = v_tail_1072_;
v_x_1063_ = v___x_1079_;
goto _start;
}
}
else
{
uint8_t v_tag_1083_; 
lean_del_object(v___x_1074_);
lean_dec(v_tail_1072_);
lean_dec(v_x_1063_);
v_tag_1083_ = 1;
struct lean_results_1 _res = {v___y_1076_, v_tag_1083_};
return _res;
}
}
}
else
{
lean_object* v___x_1069_; uint8_t v_tag_1070_; 
v___x_1069_ = l_List_reverse___redArg(v_x_1063_);
v_tag_1070_ = 0;
struct lean_results_1 _res = {v___x_1069_, v_tag_1070_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0___boxed(lean_object* v_x_1085_, lean_object* v_x_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_){
_start:
{
lean_object* v_res_1092_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0(v_x_1085_, v_x_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
v_res_1092_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1092_, 0, _res.v0);
}
lean_dec(v___y_1090_);
lean_dec_ref(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
return v_res_1092_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppGoals___lam__0(lean_object* v_goals_1096_, lean_object* v___x_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v___y_1103_; uint8_t v___y_1104_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_ContextInfo_ppGoals_spec__0(v_goals_1096_, v___x_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v___x_1105_ = ((lean_object*)(l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1));
v___x_1106_ = l_Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1(v___x_1105_, v___y_1103_);
v_tag_1107_ = 0;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
else
{
uint8_t v_tag_1108_; 
v_tag_1108_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1108_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppGoals___lam__0___boxed(lean_object* v_goals_1109_, lean_object* v___x_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppGoals___lam__0(v_goals_1109_, v___x_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
return v_res_1116_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_ppGoals___closed__0(void){
_start:
{
lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1117_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_1118_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
return v___x_1118_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_ppGoals___closed__1(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; 
v___x_1119_ = lean_unsigned_to_nat(32u);
v___x_1120_ = lean_mk_empty_array_with_capacity(v___x_1119_);
v___x_1121_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1120_);
return v___x_1121_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_ppGoals___closed__2(void){
_start:
{
size_t v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1122_ = ((size_t)5ULL);
v___x_1123_ = lean_unsigned_to_nat(0u);
v___x_1124_ = lean_unsigned_to_nat(32u);
v___x_1125_ = lean_mk_empty_array_with_capacity(v___x_1124_);
v___x_1126_ = lean_obj_once(&l_Lean_Elab_ContextInfo_ppGoals___closed__1, &l_Lean_Elab_ContextInfo_ppGoals___closed__1_once, _init_l_Lean_Elab_ContextInfo_ppGoals___closed__1);
v___x_1127_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1127_, 0, v___x_1126_);
lean_ctor_set(v___x_1127_, 1, v___x_1125_);
lean_ctor_set(v___x_1127_, 2, v___x_1123_);
lean_ctor_set(v___x_1127_, 3, v___x_1123_);
lean_ctor_set_usize(v___x_1127_, 4, v___x_1122_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_Elab_ContextInfo_ppGoals___closed__3(void){
_start:
{
lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; 
v___x_1128_ = lean_box(1);
v___x_1129_ = lean_obj_once(&l_Lean_Elab_ContextInfo_ppGoals___closed__2, &l_Lean_Elab_ContextInfo_ppGoals___closed__2_once, _init_l_Lean_Elab_ContextInfo_ppGoals___closed__2);
v___x_1130_ = lean_obj_once(&l_Lean_Elab_ContextInfo_ppGoals___closed__0, &l_Lean_Elab_ContextInfo_ppGoals___closed__0_once, _init_l_Lean_Elab_ContextInfo_ppGoals___closed__0);
v___x_1131_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v___x_1129_);
lean_ctor_set(v___x_1131_, 2, v___x_1128_);
return v___x_1131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ContextInfo_ppGoals(lean_object* v_ctx_1135_, lean_object* v_goals_1136_){
_start:
{
uint8_t v___x_1138_; 
v___x_1138_ = l_List_isEmpty___redArg(v_goals_1136_);
if (v___x_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___f_1141_; 
v___x_1139_ = lean_obj_once(&l_Lean_Elab_ContextInfo_ppGoals___closed__3, &l_Lean_Elab_ContextInfo_ppGoals___closed__3_once, _init_l_Lean_Elab_ContextInfo_ppGoals___closed__3);
v___x_1140_ = lean_box(0);
v___f_1141_ = lean_alloc_closure((void*)(l_Lean_Elab_ContextInfo_ppGoals___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1141_, 0, v_goals_1136_);
lean_closure_set(v___f_1141_, 1, v___x_1140_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ctx_1135_, v___x_1139_, v___f_1141_);
}
else
{
lean_object* v___x_1144_; uint8_t v_tag_1145_; 
lean_dec(v_goals_1136_);
lean_dec_ref(v_ctx_1135_);
v___x_1144_ = ((lean_object*)(l_Lean_Elab_ContextInfo_ppGoals___closed__5));
v_tag_1145_ = 0;
struct lean_results_1 _res = {v___x_1144_, v_tag_1145_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ContextInfo_ppGoals___boxed(lean_object* v_ctx_1146_, lean_object* v_goals_1147_, lean_object* v_a_1148_){
_start:
{
lean_object* v_res_1149_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppGoals(v_ctx_1146_, v_goals_1147_);
v_res_1149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1149_, 0, _res.v0);
}
return v_res_1149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_TacticInfo_format(lean_object* v_ctx_1159_, lean_object* v_info_1160_){
_start:
{
lean_object* v_toCommandContextInfo_1162_; lean_object* v_parentDecl_x3f_1163_; lean_object* v_autoImplicits_1164_; lean_object* v_env_1165_; lean_object* v_cmdEnv_x3f_1166_; lean_object* v_fileMap_1167_; lean_object* v_options_1168_; lean_object* v_currNamespace_1169_; lean_object* v_openDecls_1170_; lean_object* v_ngen_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1207_; 
v_toCommandContextInfo_1162_ = lean_ctor_get(v_ctx_1159_, 0);
lean_inc_ref(v_toCommandContextInfo_1162_);
v_parentDecl_x3f_1163_ = lean_ctor_get(v_ctx_1159_, 1);
v_autoImplicits_1164_ = lean_ctor_get(v_ctx_1159_, 2);
v_env_1165_ = lean_ctor_get(v_toCommandContextInfo_1162_, 0);
v_cmdEnv_x3f_1166_ = lean_ctor_get(v_toCommandContextInfo_1162_, 1);
v_fileMap_1167_ = lean_ctor_get(v_toCommandContextInfo_1162_, 2);
v_options_1168_ = lean_ctor_get(v_toCommandContextInfo_1162_, 4);
v_currNamespace_1169_ = lean_ctor_get(v_toCommandContextInfo_1162_, 5);
v_openDecls_1170_ = lean_ctor_get(v_toCommandContextInfo_1162_, 6);
v_ngen_1171_ = lean_ctor_get(v_toCommandContextInfo_1162_, 7);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_toCommandContextInfo_1162_);
if (v_isSharedCheck_1207_ == 0)
{
lean_object* v_unused_1208_; 
v_unused_1208_ = lean_ctor_get(v_toCommandContextInfo_1162_, 3);
lean_dec(v_unused_1208_);
v___x_1173_ = v_toCommandContextInfo_1162_;
v_isShared_1174_ = v_isSharedCheck_1207_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_ngen_1171_);
lean_inc(v_openDecls_1170_);
lean_inc(v_currNamespace_1169_);
lean_inc(v_options_1168_);
lean_inc(v_fileMap_1167_);
lean_inc(v_cmdEnv_x3f_1166_);
lean_inc(v_env_1165_);
lean_dec(v_toCommandContextInfo_1162_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1207_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v_toElabInfo_1175_; lean_object* v_mctxBefore_1176_; lean_object* v_goalsBefore_1177_; lean_object* v_mctxAfter_1178_; lean_object* v_goalsAfter_1179_; lean_object* v___x_1181_; 
v_toElabInfo_1175_ = lean_ctor_get(v_info_1160_, 0);
lean_inc_ref(v_toElabInfo_1175_);
v_mctxBefore_1176_ = lean_ctor_get(v_info_1160_, 1);
lean_inc_ref(v_mctxBefore_1176_);
v_goalsBefore_1177_ = lean_ctor_get(v_info_1160_, 2);
lean_inc(v_goalsBefore_1177_);
v_mctxAfter_1178_ = lean_ctor_get(v_info_1160_, 3);
lean_inc_ref(v_mctxAfter_1178_);
v_goalsAfter_1179_ = lean_ctor_get(v_info_1160_, 4);
lean_inc(v_goalsAfter_1179_);
lean_dec_ref(v_info_1160_);
lean_inc_ref(v_ngen_1171_);
lean_inc(v_openDecls_1170_);
lean_inc(v_currNamespace_1169_);
lean_inc_ref(v_options_1168_);
lean_inc_ref(v_fileMap_1167_);
lean_inc(v_cmdEnv_x3f_1166_);
lean_inc_ref(v_env_1165_);
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 3, v_mctxBefore_1176_);
v___x_1181_ = v___x_1173_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_env_1165_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_cmdEnv_x3f_1166_);
lean_ctor_set(v_reuseFailAlloc_1206_, 2, v_fileMap_1167_);
lean_ctor_set(v_reuseFailAlloc_1206_, 3, v_mctxBefore_1176_);
lean_ctor_set(v_reuseFailAlloc_1206_, 4, v_options_1168_);
lean_ctor_set(v_reuseFailAlloc_1206_, 5, v_currNamespace_1169_);
lean_ctor_set(v_reuseFailAlloc_1206_, 6, v_openDecls_1170_);
lean_ctor_set(v_reuseFailAlloc_1206_, 7, v_ngen_1171_);
v___x_1181_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
lean_object* v_ctxB_1182_; lean_object* v___x_1183_; lean_object* v_ctxA_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
lean_inc_ref_n(v_autoImplicits_1164_, 2);
lean_inc_n(v_parentDecl_x3f_1163_, 2);
v_ctxB_1182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_ctxB_1182_, 0, v___x_1181_);
lean_ctor_set(v_ctxB_1182_, 1, v_parentDecl_x3f_1163_);
lean_ctor_set(v_ctxB_1182_, 2, v_autoImplicits_1164_);
v___x_1183_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v___x_1183_, 0, v_env_1165_);
lean_ctor_set(v___x_1183_, 1, v_cmdEnv_x3f_1166_);
lean_ctor_set(v___x_1183_, 2, v_fileMap_1167_);
lean_ctor_set(v___x_1183_, 3, v_mctxAfter_1178_);
lean_ctor_set(v___x_1183_, 4, v_options_1168_);
lean_ctor_set(v___x_1183_, 5, v_currNamespace_1169_);
lean_ctor_set(v___x_1183_, 6, v_openDecls_1170_);
lean_ctor_set(v___x_1183_, 7, v_ngen_1171_);
v_ctxA_1184_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_ctxA_1184_, 0, v___x_1183_);
lean_ctor_set(v_ctxA_1184_, 1, v_parentDecl_x3f_1163_);
lean_ctor_set(v_ctxA_1184_, 2, v_autoImplicits_1164_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppGoals(v_ctxB_1182_, v_goalsBefore_1177_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_object* v___y_1187_; uint8_t v___y_1188_; 
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppGoals(v_ctxA_1184_, v_goalsAfter_1179_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
lean_object* v_stx_1189_; lean_object* v___x_1190_; lean_object* v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; uint8_t v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; uint8_t v_tag_1205_; 
v_stx_1189_ = lean_ctor_get(v_toElabInfo_1175_, 1);
lean_inc(v_stx_1189_);
v___x_1190_ = ((lean_object*)(l_Lean_Elab_TacticInfo_format___closed__1));
v___x_1191_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_1159_, v_toElabInfo_1175_);
v___x_1192_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1192_, 0, v___x_1190_);
lean_ctor_set(v___x_1192_, 1, v___x_1191_);
v___x_1193_ = ((lean_object*)(l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1));
v___x_1194_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1194_, 0, v___x_1192_);
lean_ctor_set(v___x_1194_, 1, v___x_1193_);
v___x_1195_ = lean_box(0);
v___x_1196_ = 0;
v___x_1197_ = l_Lean_Syntax_formatStx(v_stx_1189_, v___x_1195_, v___x_1196_);
v___x_1198_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1198_, 0, v___x_1194_);
lean_ctor_set(v___x_1198_, 1, v___x_1197_);
v___x_1199_ = ((lean_object*)(l_Lean_Elab_TacticInfo_format___closed__3));
v___x_1200_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1200_, 0, v___x_1198_);
lean_ctor_set(v___x_1200_, 1, v___x_1199_);
v___x_1201_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1201_, 0, v___x_1200_);
lean_ctor_set(v___x_1201_, 1, v___y_1185_);
v___x_1202_ = ((lean_object*)(l_Lean_Elab_TacticInfo_format___closed__5));
v___x_1203_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1201_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
v___x_1204_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1203_);
lean_ctor_set(v___x_1204_, 1, v___y_1187_);
v_tag_1205_ = 0;
struct lean_results_1 _res = {v___x_1204_, v_tag_1205_};
return _res;
}
else
{
lean_dec(v___y_1185_);
lean_dec_ref(v_toElabInfo_1175_);
lean_dec_ref(v_ctx_1159_);
struct lean_results_1 _res = {v___y_1187_, v___y_1188_};
return _res;
}
}
else
{
lean_dec_ref_known(v_ctxA_1184_, 3);
lean_dec(v_goalsAfter_1179_);
lean_dec_ref(v_toElabInfo_1175_);
lean_dec_ref(v_ctx_1159_);
struct lean_results_1 _res = {v___y_1185_, v___y_1186_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_TacticInfo_format___boxed(lean_object* v_ctx_1209_, lean_object* v_info_1210_, lean_object* v_a_1211_){
_start:
{
lean_object* v_res_1212_; 
{
struct lean_results_1 _res = l_Lean_Elab_TacticInfo_format(v_ctx_1209_, v_info_1210_);
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
return v_res_1212_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_MacroExpansionInfo_format(lean_object* v_ctx_1219_, lean_object* v_info_1220_){
_start:
{
lean_object* v_lctx_1222_; lean_object* v_stx_1223_; lean_object* v_output_1224_; lean_object* v___y_1225_; uint8_t v___y_1226_; lean_object* v___y_1227_; uint8_t v___y_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; uint8_t v_tag_1234_; 
v_lctx_1222_ = lean_ctor_get(v_info_1220_, 0);
lean_inc_ref_n(v_lctx_1222_, 2);
v_stx_1223_ = lean_ctor_get(v_info_1220_, 1);
lean_inc(v_stx_1223_);
v_output_1224_ = lean_ctor_get(v_info_1220_, 2);
lean_inc(v_output_1224_);
lean_dec_ref(v_info_1220_);
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppSyntax(v_ctx_1219_, v_lctx_1222_, v_stx_1223_);
v___y_1225_ = _res.v0;
v___y_1226_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Elab_ContextInfo_ppSyntax(v_ctx_1219_, v_lctx_1222_, v_output_1224_);
v___y_1227_ = _res.v0;
v___y_1228_ = _res.v1;
}
v___x_1229_ = ((lean_object*)(l_Lean_Elab_MacroExpansionInfo_format___closed__1));
v___x_1230_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1230_, 0, v___x_1229_);
lean_ctor_set(v___x_1230_, 1, v___y_1225_);
v___x_1231_ = ((lean_object*)(l_Lean_Elab_MacroExpansionInfo_format___closed__3));
v___x_1232_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1230_);
lean_ctor_set(v___x_1232_, 1, v___x_1231_);
v___x_1233_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
lean_ctor_set(v___x_1233_, 1, v___y_1227_);
v_tag_1234_ = 0;
struct lean_results_1 _res = {v___x_1233_, v_tag_1234_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_MacroExpansionInfo_format___boxed(lean_object* v_ctx_1235_, lean_object* v_info_1236_, lean_object* v_a_1237_){
_start:
{
lean_object* v_res_1238_; 
{
struct lean_results_1 _res = l_Lean_Elab_MacroExpansionInfo_format(v_ctx_1235_, v_info_1236_);
v_res_1238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1238_, 0, _res.v0);
}
lean_dec_ref(v_ctx_1235_);
return v_res_1238_;
}
}
static lean_object* _init_l_Lean_Elab_UserWidgetInfo_format___closed__0(void){
_start:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; 
v___x_1239_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_1240_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1240_, 0, v___x_1239_);
return v___x_1240_;
}
}
static lean_object* _init_l_Lean_Elab_UserWidgetInfo_format___closed__1(void){
_start:
{
uint8_t v___x_1241_; size_t v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1241_ = 1;
v___x_1242_ = ((size_t)0ULL);
v___x_1243_ = lean_obj_once(&l_Lean_Elab_UserWidgetInfo_format___closed__0, &l_Lean_Elab_UserWidgetInfo_format___closed__0_once, _init_l_Lean_Elab_UserWidgetInfo_format___closed__0);
v___x_1244_ = lean_alloc_ctor(0, 2, sizeof(size_t)*1 + 1);
lean_ctor_set(v___x_1244_, 0, v___x_1243_);
lean_ctor_set(v___x_1244_, 1, v___x_1243_);
lean_ctor_set_usize(v___x_1244_, 2, v___x_1242_);
lean_ctor_set_uint8(v___x_1244_, sizeof(void*)*3, v___x_1241_);
return v___x_1244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_UserWidgetInfo_format(lean_object* v_info_1248_){
_start:
{
lean_object* v_toWidgetInstance_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1278_; 
v_toWidgetInstance_1249_ = lean_ctor_get(v_info_1248_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_info_1248_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v_info_1248_, 1);
lean_dec(v_unused_1279_);
v___x_1251_ = v_info_1248_;
v_isShared_1252_ = v_isSharedCheck_1278_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_toWidgetInstance_1249_);
lean_dec(v_info_1248_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1278_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
lean_object* v_id_1253_; lean_object* v_props_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v_fst_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1276_; 
v_id_1253_ = lean_ctor_get(v_toWidgetInstance_1249_, 0);
lean_inc(v_id_1253_);
v_props_1254_ = lean_ctor_get(v_toWidgetInstance_1249_, 1);
lean_inc_ref(v_props_1254_);
lean_dec_ref(v_toWidgetInstance_1249_);
v___x_1255_ = lean_obj_once(&l_Lean_Elab_UserWidgetInfo_format___closed__1, &l_Lean_Elab_UserWidgetInfo_format___closed__1_once, _init_l_Lean_Elab_UserWidgetInfo_format___closed__1);
v___x_1256_ = lean_apply_1(v_props_1254_, v___x_1255_);
v_fst_1257_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1276_ == 0)
{
lean_object* v_unused_1277_; 
v_unused_1277_ = lean_ctor_get(v___x_1256_, 1);
lean_dec(v_unused_1277_);
v___x_1259_ = v___x_1256_;
v_isShared_1260_ = v_isSharedCheck_1276_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_fst_1257_);
lean_dec(v___x_1256_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1276_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; uint8_t v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1266_; 
v___x_1261_ = ((lean_object*)(l_Lean_Elab_UserWidgetInfo_format___closed__3));
v___x_1262_ = 1;
v___x_1263_ = l_Lean_Name_toString(v_id_1253_, v___x_1262_);
v___x_1264_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set_tag(v___x_1259_, 5);
lean_ctor_set(v___x_1259_, 1, v___x_1264_);
lean_ctor_set(v___x_1259_, 0, v___x_1261_);
v___x_1266_ = v___x_1259_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1261_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v___x_1264_);
v___x_1266_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1267_; lean_object* v___x_1269_; 
v___x_1267_ = ((lean_object*)(l_Lean_Elab_ContextInfo_ppGoals___lam__0___closed__1));
if (v_isShared_1252_ == 0)
{
lean_ctor_set_tag(v___x_1251_, 5);
lean_ctor_set(v___x_1251_, 1, v___x_1267_);
lean_ctor_set(v___x_1251_, 0, v___x_1266_);
v___x_1269_ = v___x_1251_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v___x_1266_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v___x_1267_);
v___x_1269_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1270_ = lean_unsigned_to_nat(80u);
v___x_1271_ = l_Lean_Json_pretty(v_fst_1257_, v___x_1270_);
v___x_1272_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1271_);
v___x_1273_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1269_);
lean_ctor_set(v___x_1273_, 1, v___x_1272_);
return v___x_1273_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FVarAliasInfo_format(lean_object* v_info_1286_){
_start:
{
lean_object* v_userName_1287_; lean_object* v_id_1288_; lean_object* v_baseId_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v_userName_1287_ = lean_ctor_get(v_info_1286_, 0);
lean_inc(v_userName_1287_);
v_id_1288_ = lean_ctor_get(v_info_1286_, 1);
lean_inc(v_id_1288_);
v_baseId_1289_ = lean_ctor_get(v_info_1286_, 2);
lean_inc(v_baseId_1289_);
lean_dec_ref(v_info_1286_);
v___x_1290_ = ((lean_object*)(l_Lean_Elab_FVarAliasInfo_format___closed__1));
v___x_1291_ = l_Lean_Name_eraseMacroScopes(v_userName_1287_);
lean_dec(v_userName_1287_);
v___x_1292_ = 1;
v___x_1293_ = l_Lean_Name_toString(v___x_1291_, v___x_1292_);
v___x_1294_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
v___x_1295_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1290_);
lean_ctor_set(v___x_1295_, 1, v___x_1294_);
v___x_1296_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__1));
v___x_1297_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1297_, 0, v___x_1295_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
v___x_1298_ = l_Lean_Name_toString(v_id_1288_, v___x_1292_);
v___x_1299_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1299_, 0, v___x_1298_);
v___x_1300_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1300_, 0, v___x_1297_);
lean_ctor_set(v___x_1300_, 1, v___x_1299_);
v___x_1301_ = ((lean_object*)(l_Lean_Elab_FVarAliasInfo_format___closed__3));
v___x_1302_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
v___x_1303_ = l_Lean_Name_toString(v_baseId_1289_, v___x_1292_);
v___x_1304_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1302_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
return v___x_1305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FieldRedeclInfo_format(lean_object* v_ctx_1309_, lean_object* v_info_1310_){
_start:
{
lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1311_ = ((lean_object*)(l_Lean_Elab_FieldRedeclInfo_format___closed__1));
v___x_1312_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_1309_, v_info_1310_);
v___x_1313_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1313_, 0, v___x_1311_);
lean_ctor_set(v___x_1313_, 1, v___x_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_FieldRedeclInfo_format___boxed(lean_object* v_ctx_1314_, lean_object* v_info_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Lean_Elab_FieldRedeclInfo_format(v_ctx_1314_, v_info_1315_);
lean_dec(v_info_1315_);
return v_res_1316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DelabTermInfo_docString_x3f(lean_object* v_ppCtx_1319_, lean_object* v_info_1320_){
_start:
{
lean_object* v_mkDocString_x3f_1322_; 
v_mkDocString_x3f_1322_ = lean_ctor_get(v_info_1320_, 2);
lean_inc(v_mkDocString_x3f_1322_);
lean_dec_ref(v_info_1320_);
if (!lean_is_scalar(v_mkDocString_x3f_1322_))
{
lean_object* v_val_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1345_; 
v_val_1325_ = lean_ctor_get(v_mkDocString_x3f_1322_, 0);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_mkDocString_x3f_1322_);
if (v_isSharedCheck_1345_ == 0)
{
v___x_1327_ = v_mkDocString_x3f_1322_;
v_isShared_1328_ = v_isSharedCheck_1345_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_val_1325_);
lean_dec(v_mkDocString_x3f_1322_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1345_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1329_; 
v___x_1329_ = lean_apply_2(v_val_1325_, v_ppCtx_1319_, lean_box(0));
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v_a_1330_; lean_object* v___x_1332_; 
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___x_1329_, 1);
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 0, v_a_1330_);
v___x_1332_ = v___x_1327_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v_a_1330_);
v___x_1332_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
uint8_t v_tag_1333_; 
v_tag_1333_ = 0;
struct lean_results_1 _res = {v___x_1332_, v_tag_1333_};
return _res;
}
}
else
{
lean_object* v_a_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1342_; 
v_a_1335_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1329_, 1);
v___x_1336_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_docString_x3f___closed__0));
v___x_1337_ = lean_io_error_to_string(v_a_1335_);
v___x_1338_ = lean_string_append(v___x_1336_, v___x_1337_);
lean_dec_ref(v___x_1337_);
v___x_1339_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1));
v___x_1340_ = lean_string_append(v___x_1338_, v___x_1339_);
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 0, v___x_1340_);
v___x_1342_ = v___x_1327_;
goto v_reusejp_1341_;
}
else
{
lean_object* v_reuseFailAlloc_1344_; 
v_reuseFailAlloc_1344_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1344_, 0, v___x_1340_);
v___x_1342_ = v_reuseFailAlloc_1344_;
goto v_reusejp_1341_;
}
v_reusejp_1341_:
{
uint8_t v_tag_1343_; 
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1323_; uint8_t v_tag_1324_; 
lean_dec_ref(v_ppCtx_1319_);
v___x_1323_ = lean_box(0);
v_tag_1324_ = 0;
struct lean_results_1 _res = {v___x_1323_, v_tag_1324_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_DelabTermInfo_docString_x3f___boxed(lean_object* v_ppCtx_1346_, lean_object* v_info_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v_res_1349_; 
{
struct lean_results_1 _res = l_Lean_Elab_DelabTermInfo_docString_x3f(v_ppCtx_1346_, v_info_1347_);
v_res_1349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1349_, 0, _res.v0);
}
return v_res_1349_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0(lean_object* v_x_1350_, lean_object* v_x_1351_){
_start:
{
if (!lean_is_scalar(v_x_1350_))
{
lean_object* v_val_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1364_; 
v_val_1353_ = lean_ctor_get(v_x_1350_, 0);
v_isSharedCheck_1364_ = !lean_is_exclusive(v_x_1350_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1355_ = v_x_1350_;
v_isShared_1356_ = v_isSharedCheck_1364_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_val_1353_);
lean_dec(v_x_1350_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1364_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1360_; 
v___x_1357_ = ((lean_object*)(l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__3));
v___x_1358_ = l_String_quote(v_val_1353_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set_tag(v___x_1355_, 3);
lean_ctor_set(v___x_1355_, 0, v___x_1358_);
v___x_1360_ = v___x_1355_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v___x_1358_);
v___x_1360_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; 
v___x_1361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1361_, 0, v___x_1357_);
lean_ctor_set(v___x_1361_, 1, v___x_1360_);
v___x_1362_ = l_Repr_addAppParen(v___x_1361_, v_x_1351_);
return v___x_1362_;
}
}
}
else
{
lean_object* v___x_1352_; 
v___x_1352_ = ((lean_object*)(l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1));
return v___x_1352_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0___boxed(lean_object* v_x_1365_, lean_object* v_x_1366_){
_start:
{
lean_object* v_res_1367_; 
v_res_1367_ = l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0(v_x_1365_, v_x_1366_);
lean_dec(v_x_1366_);
return v_res_1367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_DelabTermInfo_format(lean_object* v_ctx_1382_, lean_object* v_info_1383_){
_start:
{
lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v_toTermInfo_1391_; lean_object* v_location_x3f_1392_; uint8_t v_explicit_1393_; lean_object* v___y_1395_; 
v_toTermInfo_1391_ = lean_ctor_get(v_info_1383_, 0);
lean_inc_ref(v_toTermInfo_1391_);
v_location_x3f_1392_ = lean_ctor_get(v_info_1383_, 1);
lean_inc(v_location_x3f_1392_);
v_explicit_1393_ = lean_ctor_get_uint8(v_info_1383_, sizeof(void*)*3);
if (lean_obj_tag(v_location_x3f_1392_) == 1)
{
lean_object* v_val_1416_; lean_object* v___x_1418_; uint8_t v_isShared_1419_; uint8_t v_isSharedCheck_1477_; 
v_val_1416_ = lean_ctor_get(v_location_x3f_1392_, 0);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_location_x3f_1392_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1418_ = v_location_x3f_1392_;
v_isShared_1419_ = v_isSharedCheck_1477_;
goto v_resetjp_1417_;
}
else
{
lean_inc(v_val_1416_);
lean_dec(v_location_x3f_1392_);
v___x_1418_ = lean_box(0);
v_isShared_1419_ = v_isSharedCheck_1477_;
goto v_resetjp_1417_;
}
v_resetjp_1417_:
{
lean_object* v_range_1420_; lean_object* v_pos_1421_; lean_object* v_endPos_1422_; lean_object* v_module_1423_; lean_object* v___x_1425_; uint8_t v_isShared_1426_; uint8_t v_isSharedCheck_1475_; 
v_range_1420_ = lean_ctor_get(v_val_1416_, 1);
v_pos_1421_ = lean_ctor_get(v_range_1420_, 0);
lean_inc_ref(v_pos_1421_);
v_endPos_1422_ = lean_ctor_get(v_range_1420_, 2);
lean_inc_ref(v_endPos_1422_);
v_module_1423_ = lean_ctor_get(v_val_1416_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_val_1416_);
if (v_isSharedCheck_1475_ == 0)
{
lean_object* v_unused_1476_; 
v_unused_1476_ = lean_ctor_get(v_val_1416_, 1);
lean_dec(v_unused_1476_);
v___x_1425_ = v_val_1416_;
v_isShared_1426_ = v_isSharedCheck_1475_;
goto v_resetjp_1424_;
}
else
{
lean_inc(v_module_1423_);
lean_dec(v_val_1416_);
v___x_1425_ = lean_box(0);
v_isShared_1426_ = v_isSharedCheck_1475_;
goto v_resetjp_1424_;
}
v_resetjp_1424_:
{
lean_object* v_line_1427_; lean_object* v_column_1428_; lean_object* v___x_1430_; uint8_t v_isShared_1431_; uint8_t v_isSharedCheck_1474_; 
v_line_1427_ = lean_ctor_get(v_pos_1421_, 0);
v_column_1428_ = lean_ctor_get(v_pos_1421_, 1);
v_isSharedCheck_1474_ = !lean_is_exclusive(v_pos_1421_);
if (v_isSharedCheck_1474_ == 0)
{
v___x_1430_ = v_pos_1421_;
v_isShared_1431_ = v_isSharedCheck_1474_;
goto v_resetjp_1429_;
}
else
{
lean_inc(v_column_1428_);
lean_inc(v_line_1427_);
lean_dec(v_pos_1421_);
v___x_1430_ = lean_box(0);
v_isShared_1431_ = v_isSharedCheck_1474_;
goto v_resetjp_1429_;
}
v_resetjp_1429_:
{
lean_object* v_line_1432_; lean_object* v_column_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1473_; 
v_line_1432_ = lean_ctor_get(v_endPos_1422_, 0);
v_column_1433_ = lean_ctor_get(v_endPos_1422_, 1);
v_isSharedCheck_1473_ = !lean_is_exclusive(v_endPos_1422_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1435_ = v_endPos_1422_;
v_isShared_1436_ = v_isSharedCheck_1473_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_column_1433_);
lean_inc(v_line_1432_);
lean_dec(v_endPos_1422_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1473_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
uint8_t v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1440_; 
v___x_1437_ = 1;
v___x_1438_ = l_Lean_Name_toString(v_module_1423_, v___x_1437_);
if (v_isShared_1419_ == 0)
{
lean_ctor_set_tag(v___x_1418_, 3);
lean_ctor_set(v___x_1418_, 0, v___x_1438_);
v___x_1440_ = v___x_1418_;
goto v_reusejp_1439_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1438_);
v___x_1440_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1439_;
}
v_reusejp_1439_:
{
lean_object* v___x_1441_; lean_object* v___x_1443_; 
v___x_1441_ = ((lean_object*)(l_Lean_Elab_TermInfo_format___lam__0___closed__5));
if (v_isShared_1436_ == 0)
{
lean_ctor_set_tag(v___x_1435_, 5);
lean_ctor_set(v___x_1435_, 1, v___x_1441_);
lean_ctor_set(v___x_1435_, 0, v___x_1440_);
v___x_1443_ = v___x_1435_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1440_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1448_; 
v___x_1444_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__1));
v___x_1445_ = l_Nat_reprFast(v_line_1427_);
lean_dec(v_line_1427_);
v___x_1446_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1445_);
if (v_isShared_1431_ == 0)
{
lean_ctor_set_tag(v___x_1430_, 5);
lean_ctor_set(v___x_1430_, 1, v___x_1446_);
lean_ctor_set(v___x_1430_, 0, v___x_1444_);
v___x_1448_ = v___x_1430_;
goto v_reusejp_1447_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1444_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v___x_1446_);
v___x_1448_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1447_;
}
v_reusejp_1447_:
{
lean_object* v___x_1449_; lean_object* v___x_1451_; 
v___x_1449_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__3));
if (v_isShared_1426_ == 0)
{
lean_ctor_set_tag(v___x_1425_, 5);
lean_ctor_set(v___x_1425_, 1, v___x_1449_);
lean_ctor_set(v___x_1425_, 0, v___x_1448_);
v___x_1451_ = v___x_1425_;
goto v_reusejp_1450_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___x_1448_);
lean_ctor_set(v_reuseFailAlloc_1469_, 1, v___x_1449_);
v___x_1451_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1450_;
}
v_reusejp_1450_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1452_ = l_Nat_reprFast(v_column_1428_);
lean_dec(v_column_1428_);
v___x_1453_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1452_);
v___x_1454_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1451_);
lean_ctor_set(v___x_1454_, 1, v___x_1453_);
v___x_1455_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__5));
v___x_1456_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1456_, 0, v___x_1454_);
lean_ctor_set(v___x_1456_, 1, v___x_1455_);
v___x_1457_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1443_);
lean_ctor_set(v___x_1457_, 1, v___x_1456_);
v___x_1458_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange___closed__1));
v___x_1459_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1459_, 0, v___x_1457_);
lean_ctor_set(v___x_1459_, 1, v___x_1458_);
v___x_1460_ = l_Nat_reprFast(v_line_1432_);
lean_dec(v_line_1432_);
v___x_1461_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1461_, 0, v___x_1460_);
v___x_1462_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1444_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
lean_ctor_set(v___x_1463_, 1, v___x_1449_);
v___x_1464_ = l_Nat_reprFast(v_column_1433_);
lean_dec(v_column_1433_);
v___x_1465_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1465_, 0, v___x_1464_);
v___x_1466_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1463_);
lean_ctor_set(v___x_1466_, 1, v___x_1465_);
v___x_1467_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1467_, 0, v___x_1466_);
lean_ctor_set(v___x_1467_, 1, v___x_1455_);
v___x_1468_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1459_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
v___y_1395_ = v___x_1468_;
goto v___jp_1394_;
}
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
lean_object* v___x_1478_; 
lean_dec(v_location_x3f_1392_);
v___x_1478_ = ((lean_object*)(l_Option_format___at___00Lean_Elab_CompletionInfo_format_spec__0___closed__1));
v___y_1395_ = v___x_1478_;
goto v___jp_1394_;
}
v___jp_1385_:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; uint8_t v_tag_1390_; 
lean_inc_ref(v___y_1387_);
v___x_1388_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1388_, 0, v___y_1387_);
v___x_1389_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1389_, 0, v___y_1386_);
lean_ctor_set(v___x_1389_, 1, v___x_1388_);
v_tag_1390_ = 0;
struct lean_results_1 _res = {v___x_1389_, v_tag_1390_};
return _res;
}
v___jp_1394_:
{
lean_object* v_lctx_1396_; lean_object* v___x_1397_; lean_object* v___y_1398_; uint8_t v___y_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v_lctx_1396_ = lean_ctor_get(v_toTermInfo_1391_, 1);
lean_inc_ref(v_lctx_1396_);
v___x_1397_ = l_Lean_Elab_ContextInfo_toPPContext(v_ctx_1382_, v_lctx_1396_);
{
struct lean_results_1 _res = l_Lean_Elab_DelabTermInfo_docString_x3f(v___x_1397_, v_info_1383_);
v___y_1398_ = _res.v0;
v___y_1399_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Elab_TermInfo_format(v_ctx_1382_, v_toTermInfo_1391_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
if (v___y_1401_ == 0)
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; 
v___x_1402_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__1));
v___x_1403_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v___y_1400_);
v___x_1404_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__3));
v___x_1405_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1403_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
v___x_1406_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1406_, 0, v___x_1405_);
lean_ctor_set(v___x_1406_, 1, v___y_1395_);
v___x_1407_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__5));
v___x_1408_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1406_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
v___x_1409_ = lean_unsigned_to_nat(0u);
v___x_1410_ = l_Option_repr___at___00Lean_Elab_DelabTermInfo_format_spec__0(v___y_1398_, v___x_1409_);
v___x_1411_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1411_, 0, v___x_1408_);
lean_ctor_set(v___x_1411_, 1, v___x_1410_);
v___x_1412_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__7));
v___x_1413_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1413_, 0, v___x_1411_);
lean_ctor_set(v___x_1413_, 1, v___x_1412_);
if (v_explicit_1393_ == 0)
{
lean_object* v___x_1414_; 
v___x_1414_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__8));
v___y_1386_ = v___x_1413_;
v___y_1387_ = v___x_1414_;
goto v___jp_1385_;
}
else
{
lean_object* v___x_1415_; 
v___x_1415_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_format___closed__9));
v___y_1386_ = v___x_1413_;
v___y_1387_ = v___x_1415_;
goto v___jp_1385_;
}
}
else
{
lean_dec(v___y_1398_);
lean_dec(v___y_1395_);
struct lean_results_1 _res = {v___y_1400_, v___y_1401_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_DelabTermInfo_format___boxed(lean_object* v_ctx_1479_, lean_object* v_info_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l_Lean_Elab_DelabTermInfo_format(v_ctx_1479_, v_info_1480_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ChoiceInfo_format(lean_object* v_ctx_1486_, lean_object* v_info_1487_){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1488_ = ((lean_object*)(l_Lean_Elab_ChoiceInfo_format___closed__1));
v___x_1489_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_1486_, v_info_1487_);
v___x_1490_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1490_, 0, v___x_1488_);
lean_ctor_set(v___x_1490_, 1, v___x_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ChoiceResolutionInfo_format(lean_object* v_ctx_1503_, lean_object* v_info_1504_){
_start:
{
lean_object* v_stx_1505_; lean_object* v_chosenAltIdx_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1534_; 
v_stx_1505_ = lean_ctor_get(v_info_1504_, 0);
v_chosenAltIdx_1506_ = lean_ctor_get(v_info_1504_, 1);
v_isSharedCheck_1534_ = !lean_is_exclusive(v_info_1504_);
if (v_isSharedCheck_1534_ == 0)
{
v___x_1508_ = v_info_1504_;
v_isShared_1509_ = v_isSharedCheck_1534_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_chosenAltIdx_1506_);
lean_inc(v_stx_1505_);
lean_dec(v_info_1504_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1534_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1510_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__1));
v___x_1511_ = l_Nat_reprFast(v_chosenAltIdx_1506_);
v___x_1512_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1512_, 0, v___x_1511_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set_tag(v___x_1508_, 5);
lean_ctor_set(v___x_1508_, 1, v___x_1512_);
lean_ctor_set(v___x_1508_, 0, v___x_1510_);
v___x_1514_ = v___x_1508_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___x_1510_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; uint8_t v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1515_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__3));
v___x_1516_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1516_, 0, v___x_1514_);
lean_ctor_set(v___x_1516_, 1, v___x_1515_);
v___x_1517_ = l_Lean_Syntax_getNumArgs(v_stx_1505_);
v___x_1518_ = l_Nat_reprFast(v___x_1517_);
lean_dec(v___x_1517_);
v___x_1519_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
v___x_1520_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1520_, 0, v___x_1516_);
lean_ctor_set(v___x_1520_, 1, v___x_1519_);
v___x_1521_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__5));
v___x_1522_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1522_, 0, v___x_1520_);
lean_ctor_set(v___x_1522_, 1, v___x_1521_);
v___x_1523_ = l_Lean_Syntax_getArg(v_stx_1505_, v_chosenAltIdx_1506_);
lean_dec(v_chosenAltIdx_1506_);
v___x_1524_ = l_Lean_Syntax_getKind(v___x_1523_);
v___x_1525_ = 1;
v___x_1526_ = l_Lean_Name_toString(v___x_1524_, v___x_1525_);
v___x_1527_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1527_, 0, v___x_1526_);
v___x_1528_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1522_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
v___x_1529_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__7));
v___x_1530_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1530_, 0, v___x_1528_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v___x_1531_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange(v_ctx_1503_, v_stx_1505_);
lean_dec(v_stx_1505_);
v___x_1532_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1532_, 0, v___x_1530_);
lean_ctor_set(v___x_1532_, 1, v___x_1531_);
return v___x_1532_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_DocInfo_format(lean_object* v_ctx_1538_, lean_object* v_info_1539_){
_start:
{
lean_object* v_stx_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; uint8_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; 
v_stx_1540_ = lean_ctor_get(v_info_1539_, 1);
v___x_1541_ = ((lean_object*)(l_Lean_Elab_DocInfo_format___closed__1));
lean_inc(v_stx_1540_);
v___x_1542_ = l_Lean_Syntax_getKind(v_stx_1540_);
v___x_1543_ = 1;
v___x_1544_ = l_Lean_Name_toString(v___x_1542_, v___x_1543_);
v___x_1545_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
v___x_1546_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1546_, 0, v___x_1541_);
lean_ctor_set(v___x_1546_, 1, v___x_1545_);
v___x_1547_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo___closed__1));
v___x_1548_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1546_);
lean_ctor_set(v___x_1548_, 1, v___x_1547_);
v___x_1549_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_1538_, v_info_1539_);
v___x_1550_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1548_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_DocElabInfo_format(lean_object* v_ctx_1554_, lean_object* v_info_1555_){
_start:
{
lean_object* v_toElabInfo_1556_; lean_object* v_name_1557_; uint8_t v_kind_1558_; lean_object* v___x_1559_; uint8_t v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; 
v_toElabInfo_1556_ = lean_ctor_get(v_info_1555_, 0);
lean_inc_ref(v_toElabInfo_1556_);
v_name_1557_ = lean_ctor_get(v_info_1555_, 1);
lean_inc(v_name_1557_);
v_kind_1558_ = lean_ctor_get_uint8(v_info_1555_, sizeof(void*)*2);
lean_dec_ref(v_info_1555_);
v___x_1559_ = ((lean_object*)(l_Lean_Elab_DocElabInfo_format___closed__1));
v___x_1560_ = 1;
v___x_1561_ = l_Lean_Name_toString(v_name_1557_, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1562_, 0, v___x_1561_);
v___x_1563_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1559_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__5));
v___x_1565_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v___x_1566_ = lean_unsigned_to_nat(0u);
v___x_1567_ = l_Lean_Elab_instReprDocElabKind_repr(v_kind_1558_, v___x_1566_);
v___x_1568_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1568_, 0, v___x_1565_);
lean_ctor_set(v___x_1568_, 1, v___x_1567_);
v___x_1569_ = ((lean_object*)(l_Lean_Elab_ChoiceResolutionInfo_format___closed__7));
v___x_1570_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1568_);
lean_ctor_set(v___x_1570_, 1, v___x_1569_);
v___x_1571_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatElabInfo(v_ctx_1554_, v_toElabInfo_1556_);
v___x_1572_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1570_);
lean_ctor_set(v___x_1572_, 1, v___x_1571_);
return v___x_1572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Info_format(lean_object* v_ctx_1573_, lean_object* v_x_1574_){
_start:
{
switch(lean_ptr_tag(v_x_1574_))
{
case 0:
{
lean_object* v_i_1576_; 
v_i_1576_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1576_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_TacticInfo_format(v_ctx_1573_, v_i_1576_);
}
case 1:
{
lean_object* v_i_1579_; 
v_i_1579_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1579_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_TermInfo_format(v_ctx_1573_, v_i_1579_);
}
case 2:
{
lean_object* v_i_1582_; lean_object* v___x_1583_; uint8_t v_tag_1584_; 
v_i_1582_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1582_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1583_ = l_Lean_Elab_PartialTermInfo_format(v_ctx_1573_, v_i_1582_);
v_tag_1584_ = 0;
struct lean_results_1 _res = {v___x_1583_, v_tag_1584_};
return _res;
}
case 3:
{
lean_object* v_i_1585_; 
v_i_1585_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1585_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_CommandInfo_format(v_ctx_1573_, v_i_1585_);
}
case 4:
{
lean_object* v_i_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v_i_1588_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1588_);
lean_dec_ref_known(v_x_1574_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_MacroExpansionInfo_format(v_ctx_1573_, v_i_1588_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
lean_dec_ref(v_ctx_1573_);
struct lean_results_1 _res = {v___y_1589_, v___y_1590_};
return _res;
}
case 5:
{
lean_object* v_i_1591_; 
v_i_1591_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1591_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_OptionInfo_format(v_ctx_1573_, v_i_1591_);
}
case 6:
{
lean_object* v_i_1594_; 
v_i_1594_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1594_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_ErrorNameInfo_format(v_ctx_1573_, v_i_1594_);
}
case 7:
{
lean_object* v_i_1597_; 
v_i_1597_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1597_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_FieldInfo_format(v_ctx_1573_, v_i_1597_);
}
case 8:
{
lean_object* v_i_1600_; 
v_i_1600_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1600_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_CompletionInfo_format(v_ctx_1573_, v_i_1600_);
}
case 9:
{
lean_object* v_i_1603_; lean_object* v___x_1604_; uint8_t v_tag_1605_; 
lean_dec_ref(v_ctx_1573_);
v_i_1603_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1603_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1604_ = l_Lean_Elab_UserWidgetInfo_format(v_i_1603_);
v_tag_1605_ = 0;
struct lean_results_1 _res = {v___x_1604_, v_tag_1605_};
return _res;
}
case 10:
{
lean_object* v_i_1606_; lean_object* v___x_1607_; uint8_t v_tag_1608_; 
lean_dec_ref(v_ctx_1573_);
v_i_1606_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1606_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1607_ = l_Lean_Elab_CustomInfo_format(v_i_1606_);
v_tag_1608_ = 0;
struct lean_results_1 _res = {v___x_1607_, v_tag_1608_};
return _res;
}
case 11:
{
lean_object* v_i_1609_; lean_object* v___x_1610_; uint8_t v_tag_1611_; 
lean_dec_ref(v_ctx_1573_);
v_i_1609_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1609_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1610_ = l_Lean_Elab_FVarAliasInfo_format(v_i_1609_);
v_tag_1611_ = 0;
struct lean_results_1 _res = {v___x_1610_, v_tag_1611_};
return _res;
}
case 12:
{
lean_object* v_i_1612_; lean_object* v___x_1613_; uint8_t v_tag_1614_; 
v_i_1612_ = lean_ctor_get(v_x_1574_, 0);
lean_inc(v_i_1612_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1613_ = l_Lean_Elab_FieldRedeclInfo_format(v_ctx_1573_, v_i_1612_);
lean_dec(v_i_1612_);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1613_, v_tag_1614_};
return _res;
}
case 13:
{
lean_object* v_i_1615_; 
v_i_1615_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1615_);
lean_dec_ref_known(v_x_1574_, 1);
return l_Lean_Elab_DelabTermInfo_format(v_ctx_1573_, v_i_1615_);
}
case 14:
{
lean_object* v_i_1618_; lean_object* v___x_1619_; uint8_t v_tag_1620_; 
v_i_1618_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1618_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1619_ = l_Lean_Elab_ChoiceInfo_format(v_ctx_1573_, v_i_1618_);
v_tag_1620_ = 0;
struct lean_results_1 _res = {v___x_1619_, v_tag_1620_};
return _res;
}
case 15:
{
lean_object* v_i_1621_; lean_object* v___x_1622_; uint8_t v_tag_1623_; 
v_i_1621_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1621_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1622_ = l_Lean_Elab_ChoiceResolutionInfo_format(v_ctx_1573_, v_i_1621_);
v_tag_1623_ = 0;
struct lean_results_1 _res = {v___x_1622_, v_tag_1623_};
return _res;
}
case 16:
{
lean_object* v_i_1624_; lean_object* v___x_1625_; uint8_t v_tag_1626_; 
v_i_1624_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1624_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1625_ = l_Lean_Elab_DocInfo_format(v_ctx_1573_, v_i_1624_);
v_tag_1626_ = 0;
struct lean_results_1 _res = {v___x_1625_, v_tag_1626_};
return _res;
}
case 17:
{
lean_object* v_i_1627_; lean_object* v___x_1628_; uint8_t v_tag_1629_; 
v_i_1627_ = lean_ctor_get(v_x_1574_, 0);
lean_inc_ref(v_i_1627_);
lean_dec_ref_known(v_x_1574_, 1);
v___x_1628_ = l_Lean_Elab_DocElabInfo_format(v_ctx_1573_, v_i_1627_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Info_format___boxed(lean_object* v_ctx_1630_, lean_object* v_x_1631_, lean_object* v_a_1632_){
_start:
{
lean_object* v_res_1633_; 
{
struct lean_results_1 _res = l_Lean_Elab_Info_format(v_ctx_1630_, v_x_1631_);
v_res_1633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1633_, 0, _res.v0);
}
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0(lean_object* v_x_1634_, lean_object* v_x_1635_){
_start:
{
if (!lean_is_scalar(v_x_1635_))
{
lean_object* v_head_1636_; lean_object* v_tail_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_head_1636_ = lean_ctor_get(v_x_1635_, 0);
v_tail_1637_ = lean_ctor_get(v_x_1635_, 1);
v___x_1638_ = ((lean_object*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_formatStxRange_fmtPos___closed__2));
v___x_1639_ = lean_string_append(v_x_1634_, v___x_1638_);
v___x_1640_ = lean_expr_dbg_to_string(v_head_1636_);
v___x_1641_ = lean_string_append(v___x_1639_, v___x_1640_);
lean_dec_ref(v___x_1640_);
v_x_1634_ = v___x_1641_;
v_x_1635_ = v_tail_1637_;
goto _start;
}
else
{
return v_x_1634_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0___boxed(lean_object* v_x_1643_, lean_object* v_x_1644_){
_start:
{
lean_object* v_res_1645_; 
v_res_1645_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0(v_x_1643_, v_x_1644_);
lean_dec(v_x_1644_);
return v_res_1645_;
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0(lean_object* v_x_1648_){
_start:
{
if (!lean_is_scalar(v_x_1648_))
{
lean_object* v_tail_1650_; 
v_tail_1650_ = lean_ctor_get(v_x_1648_, 1);
if (!lean_is_scalar(v_tail_1650_))
{
lean_object* v_head_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; uint32_t v___x_1662_; lean_object* v___x_1663_; 
v_head_1657_ = lean_ctor_get(v_x_1648_, 0);
v___x_1658_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__1));
v___x_1659_ = lean_expr_dbg_to_string(v_head_1657_);
v___x_1660_ = lean_string_append(v___x_1658_, v___x_1659_);
lean_dec_ref(v___x_1659_);
v___x_1661_ = l_List_foldl___at___00List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0_spec__0(v___x_1660_, v_tail_1650_);
v___x_1662_ = 93;
v___x_1663_ = lean_string_push(v___x_1661_, v___x_1662_);
return v___x_1663_;
}
else
{
lean_object* v_head_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; 
v_head_1651_ = lean_ctor_get(v_x_1648_, 0);
v___x_1652_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__1));
v___x_1653_ = lean_expr_dbg_to_string(v_head_1651_);
v___x_1654_ = lean_string_append(v___x_1652_, v___x_1653_);
lean_dec_ref(v___x_1653_);
v___x_1655_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1));
v___x_1656_ = lean_string_append(v___x_1654_, v___x_1655_);
return v___x_1656_;
}
}
else
{
lean_object* v___x_1649_; 
v___x_1649_ = ((lean_object*)(l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___closed__0));
return v___x_1649_;
}
}
}
LEAN_EXPORT lean_object* l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0___boxed(lean_object* v_x_1664_){
_start:
{
lean_object* v_res_1665_; 
v_res_1665_ = l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0(v_x_1664_);
lean_dec(v_x_1664_);
return v_res_1665_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_PartialContextInfo_format(lean_object* v_ctx_1672_){
_start:
{
switch(lean_ptr_tag(v_ctx_1672_))
{
case 0:
{
lean_object* v___x_1673_; 
lean_dec_ref_known(v_ctx_1672_, 1);
v___x_1673_ = ((lean_object*)(l_Lean_Elab_PartialContextInfo_format___closed__1));
return v___x_1673_;
}
case 1:
{
lean_object* v_parentDecl_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1687_; 
v_parentDecl_1674_ = lean_ctor_get(v_ctx_1672_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_ctx_1672_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1676_ = v_ctx_1672_;
v_isShared_1677_ = v_isSharedCheck_1687_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_parentDecl_1674_);
lean_dec(v_ctx_1672_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1687_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1678_; uint8_t v___x_1679_; lean_object* v___x_1680_; lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1685_; 
v___x_1678_ = ((lean_object*)(l_Lean_Elab_PartialContextInfo_format___closed__2));
v___x_1679_ = 1;
v___x_1680_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_parentDecl_1674_, v___x_1679_);
v___x_1681_ = lean_string_append(v___x_1678_, v___x_1680_);
lean_dec_ref(v___x_1680_);
v___x_1682_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1));
v___x_1683_ = lean_string_append(v___x_1681_, v___x_1682_);
if (v_isShared_1677_ == 0)
{
lean_ctor_set_tag(v___x_1676_, 3);
lean_ctor_set(v___x_1676_, 0, v___x_1683_);
v___x_1685_ = v___x_1676_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1683_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
case 2:
{
lean_object* v_autoImplicits_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1703_; 
v_autoImplicits_1688_ = lean_ctor_get(v_ctx_1672_, 0);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_ctx_1672_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1690_ = v_ctx_1672_;
v_isShared_1691_ = v_isSharedCheck_1703_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_autoImplicits_1688_);
lean_dec(v_ctx_1672_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1703_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1692_ = ((lean_object*)(l_Lean_Elab_PartialContextInfo_format___closed__3));
v___x_1693_ = ((lean_object*)(l_Lean_Elab_PartialContextInfo_format___closed__4));
v___x_1694_ = lean_array_to_list(v_autoImplicits_1688_);
v___x_1695_ = l_List_toString___at___00Lean_Elab_PartialContextInfo_format_spec__0(v___x_1694_);
lean_dec(v___x_1694_);
v___x_1696_ = lean_string_append(v___x_1693_, v___x_1695_);
lean_dec_ref(v___x_1695_);
v___x_1697_ = lean_string_append(v___x_1692_, v___x_1696_);
lean_dec_ref(v___x_1696_);
v___x_1698_ = ((lean_object*)(l_Lean_Elab_DelabTermInfo_docString_x3f___closed__1));
v___x_1699_ = lean_string_append(v___x_1697_, v___x_1698_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set_tag(v___x_1690_, 3);
lean_ctor_set(v___x_1690_, 0, v___x_1699_);
v___x_1701_ = v___x_1690_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_InfoTree_format(lean_object* v_tree_1713_, lean_object* v_ctx_x3f_1714_){
_start:
{
switch(lean_ptr_tag(v_tree_1713_))
{
case 0:
{
lean_object* v_i_1716_; lean_object* v_t_1717_; lean_object* v___x_1718_; 
v_i_1716_ = lean_ctor_get(v_tree_1713_, 0);
lean_inc_ref(v_i_1716_);
v_t_1717_ = lean_ctor_get(v_tree_1713_, 1);
lean_inc_ref(v_t_1717_);
lean_dec_ref_known(v_tree_1713_, 2);
v___x_1718_ = l_Lean_Elab_PartialContextInfo_mergeIntoOuter_x3f(v_i_1716_, v_ctx_x3f_1714_);
v_tree_1713_ = v_t_1717_;
v_ctx_x3f_1714_ = v___x_1718_;
goto _start;
}
case 1:
{
if (!lean_is_scalar(v_ctx_x3f_1714_))
{
lean_object* v_i_1723_; lean_object* v_children_1724_; lean_object* v___x_1726_; uint8_t v_isShared_1727_; uint8_t v_isSharedCheck_1755_; 
v_i_1723_ = lean_ctor_get(v_tree_1713_, 0);
v_children_1724_ = lean_ctor_get(v_tree_1713_, 1);
v_isSharedCheck_1755_ = !lean_is_exclusive(v_tree_1713_);
if (v_isSharedCheck_1755_ == 0)
{
v___x_1726_ = v_tree_1713_;
v_isShared_1727_ = v_isSharedCheck_1755_;
goto v_resetjp_1725_;
}
else
{
lean_inc(v_children_1724_);
lean_inc(v_i_1723_);
lean_dec(v_tree_1713_);
v___x_1726_ = lean_box(0);
v_isShared_1727_ = v_isSharedCheck_1755_;
goto v_resetjp_1725_;
}
v_resetjp_1725_:
{
lean_object* v_val_1728_; lean_object* v___y_1729_; uint8_t v___y_1730_; 
v_val_1728_ = lean_ctor_get(v_ctx_x3f_1714_, 0);
lean_inc_ref(v_i_1723_);
lean_inc(v_val_1728_);
{
struct lean_results_1 _res = l_Lean_Elab_Info_format(v_val_1728_, v_i_1723_);
v___y_1729_ = _res.v0;
v___y_1730_ = _res.v1;
}
if (v___y_1730_ == 0)
{
lean_object* v_size_1731_; lean_object* v___x_1732_; uint8_t v___x_1733_; 
v_size_1731_ = lean_ctor_get(v_children_1724_, 2);
v___x_1732_ = lean_unsigned_to_nat(0u);
v___x_1733_ = lean_nat_dec_eq(v_size_1731_, v___x_1732_);
if (v___x_1733_ == 0)
{
lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___y_1737_; uint8_t v___y_1738_; 
v___x_1734_ = l_Lean_Elab_Info_updateContext_x3f(v_ctx_x3f_1714_, v_i_1723_);
lean_dec_ref(v_i_1723_);
v___x_1735_ = l_Lean_PersistentArray_toList___redArg(v_children_1724_);
lean_dec_ref(v_children_1724_);
v___x_1736_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0(v___x_1734_, v___x_1735_, v___x_1736_);
v___y_1737_ = _res.v0;
v___y_1738_ = _res.v1;
}
if (v___y_1738_ == 0)
{
lean_object* v___x_1739_; lean_object* v___x_1741_; 
v___x_1739_ = ((lean_object*)(l_Lean_Elab_InfoTree_format___closed__3));
if (v_isShared_1727_ == 0)
{
lean_ctor_set_tag(v___x_1726_, 5);
lean_ctor_set(v___x_1726_, 1, v___y_1729_);
lean_ctor_set(v___x_1726_, 0, v___x_1739_);
v___x_1741_ = v___x_1726_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___y_1729_);
v___x_1741_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v_tag_1746_; 
v___x_1742_ = lean_box(1);
v___x_1743_ = l_Std_Format_prefixJoin___at___00Lean_Elab_ContextInfo_ppGoals_spec__1(v___x_1742_, v___y_1737_);
v___x_1744_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1741_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
v___x_1745_ = l_Std_Format_nestD(v___x_1744_);
v_tag_1746_ = 0;
struct lean_results_1 _res = {v___x_1745_, v_tag_1746_};
return _res;
}
}
else
{
uint8_t v_tag_1748_; 
lean_dec(v___y_1729_);
lean_del_object(v___x_1726_);
v_tag_1748_ = 1;
struct lean_results_1 _res = {v___y_1737_, v_tag_1748_};
return _res;
}
}
else
{
lean_object* v___x_1749_; lean_object* v___x_1751_; 
lean_dec_ref(v_children_1724_);
lean_dec_ref_known(v_ctx_x3f_1714_, 1);
lean_dec_ref(v_i_1723_);
v___x_1749_ = ((lean_object*)(l_Lean_Elab_InfoTree_format___closed__3));
if (v_isShared_1727_ == 0)
{
lean_ctor_set_tag(v___x_1726_, 5);
lean_ctor_set(v___x_1726_, 1, v___y_1729_);
lean_ctor_set(v___x_1726_, 0, v___x_1749_);
v___x_1751_ = v___x_1726_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1754_; 
v_reuseFailAlloc_1754_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1754_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1754_, 1, v___y_1729_);
v___x_1751_ = v_reuseFailAlloc_1754_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
lean_object* v___x_1752_; uint8_t v_tag_1753_; 
v___x_1752_ = l_Std_Format_nestD(v___x_1751_);
v_tag_1753_ = 0;
struct lean_results_1 _res = {v___x_1752_, v_tag_1753_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1726_);
lean_dec_ref(v_children_1724_);
lean_dec_ref_known(v_ctx_x3f_1714_, 1);
lean_dec_ref(v_i_1723_);
struct lean_results_1 _res = {v___y_1729_, v___y_1730_};
return _res;
}
}
}
else
{
lean_object* v___x_1721_; uint8_t v_tag_1722_; 
lean_dec_ref_known(v_tree_1713_, 2);
v___x_1721_ = ((lean_object*)(l_Lean_Elab_InfoTree_format___closed__1));
v_tag_1722_ = 0;
struct lean_results_1 _res = {v___x_1721_, v_tag_1722_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_1756_; lean_object* v___x_1758_; uint8_t v_isShared_1759_; uint8_t v_isSharedCheck_1769_; 
lean_dec(v_ctx_x3f_1714_);
v_mvarId_1756_ = lean_ctor_get(v_tree_1713_, 0);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_tree_1713_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1758_ = v_tree_1713_;
v_isShared_1759_ = v_isSharedCheck_1769_;
goto v_resetjp_1757_;
}
else
{
lean_inc(v_mvarId_1756_);
lean_dec(v_tree_1713_);
v___x_1758_ = lean_box(0);
v_isShared_1759_ = v_isSharedCheck_1769_;
goto v_resetjp_1757_;
}
v_resetjp_1757_:
{
lean_object* v___x_1760_; uint8_t v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1764_; 
v___x_1760_ = ((lean_object*)(l_Lean_Elab_InfoTree_format___closed__5));
v___x_1761_ = 1;
v___x_1762_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_mvarId_1756_, v___x_1761_);
if (v_isShared_1759_ == 0)
{
lean_ctor_set_tag(v___x_1758_, 3);
lean_ctor_set(v___x_1758_, 0, v___x_1762_);
v___x_1764_ = v___x_1758_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1762_);
v___x_1764_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
lean_object* v___x_1765_; lean_object* v___x_1766_; uint8_t v_tag_1767_; 
v___x_1765_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1760_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
v___x_1766_ = l_Std_Format_nestD(v___x_1765_);
v_tag_1767_ = 0;
struct lean_results_1 _res = {v___x_1766_, v_tag_1767_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0(lean_object* v___x_1770_, lean_object* v_x_1771_, lean_object* v_x_1772_){
_start:
{
if (!lean_is_scalar(v_x_1771_))
{
lean_object* v_head_1776_; lean_object* v_tail_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1789_; 
v_head_1776_ = lean_ctor_get(v_x_1771_, 0);
v_tail_1777_ = lean_ctor_get(v_x_1771_, 1);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_x_1771_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1779_ = v_x_1771_;
v_isShared_1780_ = v_isSharedCheck_1789_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_tail_1777_);
lean_inc(v_head_1776_);
lean_dec(v_x_1771_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1789_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___y_1781_; uint8_t v___y_1782_; 
lean_inc(v___x_1770_);
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_head_1776_, v___x_1770_);
v___y_1781_ = _res.v0;
v___y_1782_ = _res.v1;
}
if (v___y_1782_ == 0)
{
lean_object* v___x_1784_; 
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 1, v_x_1772_);
lean_ctor_set(v___x_1779_, 0, v___y_1781_);
v___x_1784_ = v___x_1779_;
goto v_reusejp_1783_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v___y_1781_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v_x_1772_);
v___x_1784_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1783_;
}
v_reusejp_1783_:
{
v_x_1771_ = v_tail_1777_;
v_x_1772_ = v___x_1784_;
goto _start;
}
}
else
{
uint8_t v_tag_1788_; 
lean_del_object(v___x_1779_);
lean_dec(v_tail_1777_);
lean_dec(v_x_1772_);
lean_dec(v___x_1770_);
v_tag_1788_ = 1;
struct lean_results_1 _res = {v___y_1781_, v_tag_1788_};
return _res;
}
}
}
else
{
lean_object* v___x_1774_; uint8_t v_tag_1775_; 
lean_dec(v___x_1770_);
v___x_1774_ = l_List_reverse___redArg(v_x_1772_);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v___x_1774_, v_tag_1775_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0___boxed(lean_object* v___x_1790_, lean_object* v_x_1791_, lean_object* v_x_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v_res_1794_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Elab_InfoTree_format_spec__0(v___x_1790_, v_x_1791_, v_x_1792_);
v_res_1794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1794_, 0, _res.v0);
}
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_InfoTree_format___boxed(lean_object* v_tree_1795_, lean_object* v_ctx_x3f_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
{
struct lean_results_1 _res = l_Lean_Elab_InfoTree_format(v_tree_1795_, v_ctx_x3f_1796_);
v_res_1798_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1798_, 0, _res.v0);
}
return v_res_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg___lam__0(lean_object* v_f_1799_, lean_object* v_s_1800_){
_start:
{
uint8_t v_enabled_1801_; lean_object* v_assignment_1802_; lean_object* v_lazyAssignment_1803_; lean_object* v_trees_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1812_; 
v_enabled_1801_ = lean_ctor_get_uint8(v_s_1800_, sizeof(void*)*3);
v_assignment_1802_ = lean_ctor_get(v_s_1800_, 0);
v_lazyAssignment_1803_ = lean_ctor_get(v_s_1800_, 1);
v_trees_1804_ = lean_ctor_get(v_s_1800_, 2);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_s_1800_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1806_ = v_s_1800_;
v_isShared_1807_ = v_isSharedCheck_1812_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_trees_1804_);
lean_inc(v_lazyAssignment_1803_);
lean_inc(v_assignment_1802_);
lean_dec(v_s_1800_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1812_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1808_; lean_object* v___x_1810_; 
v___x_1808_ = lean_apply_1(v_f_1799_, v_trees_1804_);
if (v_isShared_1807_ == 0)
{
lean_ctor_set(v___x_1806_, 2, v___x_1808_);
v___x_1810_ = v___x_1806_;
goto v_reusejp_1809_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v_assignment_1802_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_lazyAssignment_1803_);
lean_ctor_set(v_reuseFailAlloc_1811_, 2, v___x_1808_);
lean_ctor_set_uint8(v_reuseFailAlloc_1811_, sizeof(void*)*3, v_enabled_1801_);
v___x_1810_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1809_;
}
v_reusejp_1809_:
{
return v___x_1810_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg(lean_object* v_inst_1813_, lean_object* v_f_1814_){
_start:
{
lean_object* v_modifyInfoState_1815_; lean_object* v___f_1816_; lean_object* v___x_1817_; 
v_modifyInfoState_1815_ = lean_ctor_get(v_inst_1813_, 1);
lean_inc(v_modifyInfoState_1815_);
lean_dec_ref(v_inst_1813_);
v___f_1816_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1816_, 0, v_f_1814_);
v___x_1817_ = lean_apply_1(v_modifyInfoState_1815_, v___f_1816_);
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees(lean_object* v_m_1818_, lean_object* v_inst_1819_, lean_object* v_f_1820_){
_start:
{
lean_object* v_modifyInfoState_1821_; lean_object* v___f_1822_; lean_object* v___x_1823_; 
v_modifyInfoState_1821_ = lean_ctor_get(v_inst_1819_, 1);
lean_inc(v_modifyInfoState_1821_);
lean_dec_ref(v_inst_1819_);
v___f_1822_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_modifyInfoTrees___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1822_, 0, v_f_1820_);
v___x_1823_ = lean_apply_1(v_modifyInfoState_1821_, v___f_1822_);
return v___x_1823_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; 
v___x_1824_ = lean_unsigned_to_nat(32u);
v___x_1825_ = lean_mk_empty_array_with_capacity(v___x_1824_);
v___x_1826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1826_, 0, v___x_1825_);
return v___x_1826_;
}
}
static lean_object* _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1(void){
_start:
{
size_t v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1827_ = ((size_t)5ULL);
v___x_1828_ = lean_unsigned_to_nat(0u);
v___x_1829_ = lean_unsigned_to_nat(32u);
v___x_1830_ = lean_mk_empty_array_with_capacity(v___x_1829_);
v___x_1831_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0, &l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0_once, _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__0);
v___x_1832_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1832_, 0, v___x_1831_);
lean_ctor_set(v___x_1832_, 1, v___x_1830_);
lean_ctor_set(v___x_1832_, 2, v___x_1828_);
lean_ctor_set(v___x_1832_, 3, v___x_1828_);
lean_ctor_set_usize(v___x_1832_, 4, v___x_1827_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__0(lean_object* v_s_1833_){
_start:
{
uint8_t v_enabled_1834_; lean_object* v_assignment_1835_; lean_object* v_lazyAssignment_1836_; lean_object* v___x_1838_; uint8_t v_isShared_1839_; uint8_t v_isSharedCheck_1844_; 
v_enabled_1834_ = lean_ctor_get_uint8(v_s_1833_, sizeof(void*)*3);
v_assignment_1835_ = lean_ctor_get(v_s_1833_, 0);
v_lazyAssignment_1836_ = lean_ctor_get(v_s_1833_, 1);
v_isSharedCheck_1844_ = !lean_is_exclusive(v_s_1833_);
if (v_isSharedCheck_1844_ == 0)
{
lean_object* v_unused_1845_; 
v_unused_1845_ = lean_ctor_get(v_s_1833_, 2);
lean_dec(v_unused_1845_);
v___x_1838_ = v_s_1833_;
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
else
{
lean_inc(v_lazyAssignment_1836_);
lean_inc(v_assignment_1835_);
lean_dec(v_s_1833_);
v___x_1838_ = lean_box(0);
v_isShared_1839_ = v_isSharedCheck_1844_;
goto v_resetjp_1837_;
}
v_resetjp_1837_:
{
lean_object* v___x_1840_; lean_object* v___x_1842_; 
v___x_1840_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1, &l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1);
if (v_isShared_1839_ == 0)
{
lean_ctor_set(v___x_1838_, 2, v___x_1840_);
v___x_1842_ = v___x_1838_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1843_; 
v_reuseFailAlloc_1843_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1843_, 0, v_assignment_1835_);
lean_ctor_set(v_reuseFailAlloc_1843_, 1, v_lazyAssignment_1836_);
lean_ctor_set(v_reuseFailAlloc_1843_, 2, v___x_1840_);
lean_ctor_set_uint8(v_reuseFailAlloc_1843_, sizeof(void*)*3, v_enabled_1834_);
v___x_1842_ = v_reuseFailAlloc_1843_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
return v___x_1842_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__1(lean_object* v_toPure_1846_, lean_object* v_trees_1847_, lean_object* v_____r_1848_){
_start:
{
lean_object* v___x_1849_; 
v___x_1849_ = lean_apply_2(v_toPure_1846_, lean_box(0), v_trees_1847_);
return v___x_1849_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg___lam__2(lean_object* v_toPure_1850_, lean_object* v_modifyInfoState_1851_, lean_object* v___f_1852_, lean_object* v_toBind_1853_, lean_object* v_____do__lift_1854_){
_start:
{
lean_object* v_trees_1855_; lean_object* v___f_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v_trees_1855_ = lean_ctor_get(v_____do__lift_1854_, 2);
lean_inc_ref(v_trees_1855_);
lean_dec_ref(v_____do__lift_1854_);
v___f_1856_ = lean_alloc_closure((void*)(l_Lean_Elab_getResetInfoTrees___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1856_, 0, v_toPure_1850_);
lean_closure_set(v___f_1856_, 1, v_trees_1855_);
v___x_1857_ = lean_apply_1(v_modifyInfoState_1851_, v___f_1852_);
v___x_1858_ = lean_apply_4(v_toBind_1853_, lean_box(0), lean_box(0), v___x_1857_, v___f_1856_);
return v___x_1858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees___redArg(lean_object* v_inst_1860_, lean_object* v_inst_1861_){
_start:
{
lean_object* v_toApplicative_1862_; lean_object* v_toBind_1863_; lean_object* v_getInfoState_1864_; lean_object* v_modifyInfoState_1865_; lean_object* v_toPure_1866_; lean_object* v___f_1867_; lean_object* v___f_1868_; lean_object* v___x_1869_; 
v_toApplicative_1862_ = lean_ctor_get(v_inst_1860_, 0);
lean_inc_ref(v_toApplicative_1862_);
v_toBind_1863_ = lean_ctor_get(v_inst_1860_, 1);
lean_inc_n(v_toBind_1863_, 2);
lean_dec_ref(v_inst_1860_);
v_getInfoState_1864_ = lean_ctor_get(v_inst_1861_, 0);
lean_inc(v_getInfoState_1864_);
v_modifyInfoState_1865_ = lean_ctor_get(v_inst_1861_, 1);
lean_inc(v_modifyInfoState_1865_);
lean_dec_ref(v_inst_1861_);
v_toPure_1866_ = lean_ctor_get(v_toApplicative_1862_, 1);
lean_inc(v_toPure_1866_);
lean_dec_ref(v_toApplicative_1862_);
v___f_1867_ = ((lean_object*)(l_Lean_Elab_getResetInfoTrees___redArg___closed__0));
v___f_1868_ = lean_alloc_closure((void*)(l_Lean_Elab_getResetInfoTrees___redArg___lam__2), 5, 4);
lean_closure_set(v___f_1868_, 0, v_toPure_1866_);
lean_closure_set(v___f_1868_, 1, v_modifyInfoState_1865_);
lean_closure_set(v___f_1868_, 2, v___f_1867_);
lean_closure_set(v___f_1868_, 3, v_toBind_1863_);
v___x_1869_ = lean_apply_4(v_toBind_1863_, lean_box(0), lean_box(0), v_getInfoState_1864_, v___f_1868_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getResetInfoTrees(lean_object* v_m_1870_, lean_object* v_inst_1871_, lean_object* v_inst_1872_){
_start:
{
lean_object* v___x_1873_; 
v___x_1873_ = l_Lean_Elab_getResetInfoTrees___redArg(v_inst_1871_, v_inst_1872_);
return v___x_1873_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__0(lean_object* v_t_1874_, lean_object* v_s_1875_){
_start:
{
uint8_t v_enabled_1876_; lean_object* v_assignment_1877_; lean_object* v_lazyAssignment_1878_; lean_object* v_trees_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1887_; 
v_enabled_1876_ = lean_ctor_get_uint8(v_s_1875_, sizeof(void*)*3);
v_assignment_1877_ = lean_ctor_get(v_s_1875_, 0);
v_lazyAssignment_1878_ = lean_ctor_get(v_s_1875_, 1);
v_trees_1879_ = lean_ctor_get(v_s_1875_, 2);
v_isSharedCheck_1887_ = !lean_is_exclusive(v_s_1875_);
if (v_isSharedCheck_1887_ == 0)
{
v___x_1881_ = v_s_1875_;
v_isShared_1882_ = v_isSharedCheck_1887_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_trees_1879_);
lean_inc(v_lazyAssignment_1878_);
lean_inc(v_assignment_1877_);
lean_dec(v_s_1875_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1887_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1883_; lean_object* v___x_1885_; 
v___x_1883_ = l_Lean_PersistentArray_push___redArg(v_trees_1879_, v_t_1874_);
if (v_isShared_1882_ == 0)
{
lean_ctor_set(v___x_1881_, 2, v___x_1883_);
v___x_1885_ = v___x_1881_;
goto v_reusejp_1884_;
}
else
{
lean_object* v_reuseFailAlloc_1886_; 
v_reuseFailAlloc_1886_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1886_, 0, v_assignment_1877_);
lean_ctor_set(v_reuseFailAlloc_1886_, 1, v_lazyAssignment_1878_);
lean_ctor_set(v_reuseFailAlloc_1886_, 2, v___x_1883_);
lean_ctor_set_uint8(v_reuseFailAlloc_1886_, sizeof(void*)*3, v_enabled_1876_);
v___x_1885_ = v_reuseFailAlloc_1886_;
goto v_reusejp_1884_;
}
v_reusejp_1884_:
{
return v___x_1885_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__1(lean_object* v_toPure_1888_, lean_object* v_modifyInfoState_1889_, lean_object* v___f_1890_, lean_object* v_____do__lift_1891_){
_start:
{
uint8_t v_enabled_1892_; 
v_enabled_1892_ = lean_ctor_get_uint8(v_____do__lift_1891_, sizeof(void*)*3);
if (v_enabled_1892_ == 0)
{
lean_object* v___x_1893_; lean_object* v___x_1894_; 
lean_dec_ref(v___f_1890_);
lean_dec(v_modifyInfoState_1889_);
v___x_1893_ = lean_box(0);
v___x_1894_ = lean_apply_2(v_toPure_1888_, lean_box(0), v___x_1893_);
return v___x_1894_;
}
else
{
lean_object* v___x_1895_; 
lean_dec(v_toPure_1888_);
v___x_1895_ = lean_apply_1(v_modifyInfoState_1889_, v___f_1890_);
return v___x_1895_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg___lam__1___boxed(lean_object* v_toPure_1896_, lean_object* v_modifyInfoState_1897_, lean_object* v___f_1898_, lean_object* v_____do__lift_1899_){
_start:
{
lean_object* v_res_1900_; 
v_res_1900_ = l_Lean_Elab_pushInfoTree___redArg___lam__1(v_toPure_1896_, v_modifyInfoState_1897_, v___f_1898_, v_____do__lift_1899_);
lean_dec_ref(v_____do__lift_1899_);
return v_res_1900_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___redArg(lean_object* v_inst_1901_, lean_object* v_inst_1902_, lean_object* v_t_1903_){
_start:
{
lean_object* v_toApplicative_1904_; lean_object* v_toBind_1905_; lean_object* v_getInfoState_1906_; lean_object* v_modifyInfoState_1907_; lean_object* v_toPure_1908_; lean_object* v___f_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; 
v_toApplicative_1904_ = lean_ctor_get(v_inst_1901_, 0);
lean_inc_ref(v_toApplicative_1904_);
v_toBind_1905_ = lean_ctor_get(v_inst_1901_, 1);
lean_inc(v_toBind_1905_);
lean_dec_ref(v_inst_1901_);
v_getInfoState_1906_ = lean_ctor_get(v_inst_1902_, 0);
lean_inc(v_getInfoState_1906_);
v_modifyInfoState_1907_ = lean_ctor_get(v_inst_1902_, 1);
lean_inc(v_modifyInfoState_1907_);
lean_dec_ref(v_inst_1902_);
v_toPure_1908_ = lean_ctor_get(v_toApplicative_1904_, 1);
lean_inc(v_toPure_1908_);
lean_dec_ref(v_toApplicative_1904_);
v___f_1909_ = lean_alloc_closure((void*)(l_Lean_Elab_pushInfoTree___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1909_, 0, v_t_1903_);
v___f_1910_ = lean_alloc_closure((void*)(l_Lean_Elab_pushInfoTree___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1910_, 0, v_toPure_1908_);
lean_closure_set(v___f_1910_, 1, v_modifyInfoState_1907_);
lean_closure_set(v___f_1910_, 2, v___f_1909_);
v___x_1911_ = lean_apply_4(v_toBind_1905_, lean_box(0), lean_box(0), v_getInfoState_1906_, v___f_1910_);
return v___x_1911_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree(lean_object* v_m_1912_, lean_object* v_inst_1913_, lean_object* v_inst_1914_, lean_object* v_t_1915_){
_start:
{
lean_object* v___x_1916_; 
v___x_1916_ = l_Lean_Elab_pushInfoTree___redArg(v_inst_1913_, v_inst_1914_, v_t_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg___lam__0(lean_object* v_toPure_1917_, lean_object* v_t_1918_, lean_object* v_inst_1919_, lean_object* v_inst_1920_, lean_object* v_____do__lift_1921_){
_start:
{
uint8_t v_enabled_1922_; 
v_enabled_1922_ = lean_ctor_get_uint8(v_____do__lift_1921_, sizeof(void*)*3);
if (v_enabled_1922_ == 0)
{
lean_object* v___x_1923_; lean_object* v___x_1924_; 
lean_dec_ref(v_inst_1920_);
lean_dec_ref(v_inst_1919_);
lean_dec_ref(v_t_1918_);
v___x_1923_ = lean_box(0);
v___x_1924_ = lean_apply_2(v_toPure_1917_, lean_box(0), v___x_1923_);
return v___x_1924_;
}
else
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
lean_dec(v_toPure_1917_);
v___x_1925_ = lean_unsigned_to_nat(32u);
v___x_1926_ = lean_mk_empty_array_with_capacity(v___x_1925_);
lean_dec_ref(v___x_1926_);
v___x_1927_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1, &l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1);
v___x_1928_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1928_, 0, v_t_1918_);
lean_ctor_set(v___x_1928_, 1, v___x_1927_);
v___x_1929_ = l_Lean_Elab_pushInfoTree___redArg(v_inst_1919_, v_inst_1920_, v___x_1928_);
return v___x_1929_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg___lam__0___boxed(lean_object* v_toPure_1930_, lean_object* v_t_1931_, lean_object* v_inst_1932_, lean_object* v_inst_1933_, lean_object* v_____do__lift_1934_){
_start:
{
lean_object* v_res_1935_; 
v_res_1935_ = l_Lean_Elab_pushInfoLeaf___redArg___lam__0(v_toPure_1930_, v_t_1931_, v_inst_1932_, v_inst_1933_, v_____do__lift_1934_);
lean_dec_ref(v_____do__lift_1934_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___redArg(lean_object* v_inst_1936_, lean_object* v_inst_1937_, lean_object* v_t_1938_){
_start:
{
lean_object* v_toApplicative_1939_; lean_object* v_toBind_1940_; lean_object* v_getInfoState_1941_; lean_object* v_toPure_1942_; lean_object* v___f_1943_; lean_object* v___x_1944_; 
v_toApplicative_1939_ = lean_ctor_get(v_inst_1936_, 0);
v_toBind_1940_ = lean_ctor_get(v_inst_1936_, 1);
lean_inc(v_toBind_1940_);
v_getInfoState_1941_ = lean_ctor_get(v_inst_1937_, 0);
lean_inc(v_getInfoState_1941_);
v_toPure_1942_ = lean_ctor_get(v_toApplicative_1939_, 1);
lean_inc(v_toPure_1942_);
v___f_1943_ = lean_alloc_closure((void*)(l_Lean_Elab_pushInfoLeaf___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1943_, 0, v_toPure_1942_);
lean_closure_set(v___f_1943_, 1, v_t_1938_);
lean_closure_set(v___f_1943_, 2, v_inst_1936_);
lean_closure_set(v___f_1943_, 3, v_inst_1937_);
v___x_1944_ = lean_apply_4(v_toBind_1940_, lean_box(0), lean_box(0), v_getInfoState_1941_, v___f_1943_);
return v___x_1944_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf(lean_object* v_m_1945_, lean_object* v_inst_1946_, lean_object* v_inst_1947_, lean_object* v_t_1948_){
_start:
{
lean_object* v___x_1949_; 
v___x_1949_ = l_Lean_Elab_pushInfoLeaf___redArg(v_inst_1946_, v_inst_1947_, v_t_1948_);
return v___x_1949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo___redArg(lean_object* v_inst_1950_, lean_object* v_inst_1951_, lean_object* v_info_1952_){
_start:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; 
v___x_1953_ = lean_alloc_ctor(8, 1, 0);
lean_ctor_set(v___x_1953_, 0, v_info_1952_);
v___x_1954_ = l_Lean_Elab_pushInfoLeaf___redArg(v_inst_1950_, v_inst_1951_, v___x_1953_);
return v___x_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addCompletionInfo(lean_object* v_m_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_info_1958_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_Lean_Elab_addCompletionInfo___redArg(v_inst_1956_, v_inst_1957_, v_info_1958_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___redArg___lam__0(lean_object* v_stx_1960_, lean_object* v_expectedType_x3f_1961_, lean_object* v_inst_1962_, lean_object* v_inst_1963_, lean_object* v_____do__lift_1964_){
_start:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; uint8_t v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v___x_1965_ = lean_box(0);
v___x_1966_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
lean_ctor_set(v___x_1966_, 1, v_stx_1960_);
v___x_1967_ = l_Lean_LocalContext_empty;
v___x_1968_ = 0;
v___x_1969_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1969_, 0, v___x_1966_);
lean_ctor_set(v___x_1969_, 1, v___x_1967_);
lean_ctor_set(v___x_1969_, 2, v_expectedType_x3f_1961_);
lean_ctor_set(v___x_1969_, 3, v_____do__lift_1964_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*4, v___x_1968_);
lean_ctor_set_uint8(v___x_1969_, sizeof(void*)*4 + 1, v___x_1968_);
v___x_1970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1970_, 0, v___x_1969_);
v___x_1971_ = l_Lean_Elab_pushInfoLeaf___redArg(v_inst_1962_, v_inst_1963_, v___x_1970_);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___redArg(lean_object* v_inst_1972_, lean_object* v_inst_1973_, lean_object* v_inst_1974_, lean_object* v_inst_1975_, lean_object* v_stx_1976_, lean_object* v_n_1977_, lean_object* v_expectedType_x3f_1978_){
_start:
{
lean_object* v_toBind_1979_; lean_object* v___f_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; 
v_toBind_1979_ = lean_ctor_get(v_inst_1972_, 1);
lean_inc(v_toBind_1979_);
lean_inc_ref(v_inst_1972_);
v___f_1980_ = lean_alloc_closure((void*)(l_Lean_Elab_addConstInfo___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1980_, 0, v_stx_1976_);
lean_closure_set(v___f_1980_, 1, v_expectedType_x3f_1978_);
lean_closure_set(v___f_1980_, 2, v_inst_1972_);
lean_closure_set(v___f_1980_, 3, v_inst_1973_);
v___x_1981_ = l_Lean_mkConstWithLevelParams___redArg(v_inst_1972_, v_inst_1974_, v_inst_1975_, v_n_1977_);
v___x_1982_ = lean_apply_4(v_toBind_1979_, lean_box(0), lean_box(0), v___x_1981_, v___f_1980_);
return v___x_1982_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo(lean_object* v_m_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_inst_1986_, lean_object* v_inst_1987_, lean_object* v_stx_1988_, lean_object* v_n_1989_, lean_object* v_expectedType_x3f_1990_){
_start:
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Lean_Elab_addConstInfo___redArg(v_inst_1984_, v_inst_1985_, v_inst_1986_, v_inst_1987_, v_stx_1988_, v_n_1989_, v_expectedType_x3f_1990_);
return v___x_1991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg(lean_object* v_t_1992_, lean_object* v___y_1993_){
_start:
{
lean_object* v___x_1995_; lean_object* v_infoState_1996_; uint8_t v_enabled_1997_; 
v___x_1995_ = lean_st_ref_get(v___y_1993_);
v_infoState_1996_ = lean_ctor_get(v___x_1995_, 8);
lean_inc_ref(v_infoState_1996_);
lean_dec(v___x_1995_);
v_enabled_1997_ = lean_ctor_get_uint8(v_infoState_1996_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1996_);
if (v_enabled_1997_ == 0)
{
lean_object* v___x_1998_; uint8_t v_tag_1999_; 
lean_dec_ref(v_t_1992_);
v___x_1998_ = lean_box(0);
v_tag_1999_ = 0;
struct lean_results_1 _res = {v___x_1998_, v_tag_1999_};
return _res;
}
else
{
lean_object* v___x_2000_; lean_object* v_infoState_2001_; lean_object* v_env_2002_; lean_object* v_nextMacroScope_2003_; lean_object* v_ngen_2004_; lean_object* v_auxDeclNGen_2005_; lean_object* v_traceState_2006_; lean_object* v_cache_2007_; lean_object* v_recordedDeps_2008_; lean_object* v_messages_2009_; lean_object* v_snapshotTasks_2010_; lean_object* v___x_2012_; uint8_t v_isShared_2013_; uint8_t v_isSharedCheck_2032_; 
v___x_2000_ = lean_st_ref_take(v___y_1993_);
v_infoState_2001_ = lean_ctor_get(v___x_2000_, 8);
v_env_2002_ = lean_ctor_get(v___x_2000_, 0);
v_nextMacroScope_2003_ = lean_ctor_get(v___x_2000_, 1);
v_ngen_2004_ = lean_ctor_get(v___x_2000_, 2);
v_auxDeclNGen_2005_ = lean_ctor_get(v___x_2000_, 3);
v_traceState_2006_ = lean_ctor_get(v___x_2000_, 4);
v_cache_2007_ = lean_ctor_get(v___x_2000_, 5);
v_recordedDeps_2008_ = lean_ctor_get(v___x_2000_, 6);
v_messages_2009_ = lean_ctor_get(v___x_2000_, 7);
v_snapshotTasks_2010_ = lean_ctor_get(v___x_2000_, 9);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___x_2000_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2012_ = v___x_2000_;
v_isShared_2013_ = v_isSharedCheck_2032_;
goto v_resetjp_2011_;
}
else
{
lean_inc(v_snapshotTasks_2010_);
lean_inc(v_infoState_2001_);
lean_inc(v_messages_2009_);
lean_inc(v_recordedDeps_2008_);
lean_inc(v_cache_2007_);
lean_inc(v_traceState_2006_);
lean_inc(v_auxDeclNGen_2005_);
lean_inc(v_ngen_2004_);
lean_inc(v_nextMacroScope_2003_);
lean_inc(v_env_2002_);
lean_dec(v___x_2000_);
v___x_2012_ = lean_box(0);
v_isShared_2013_ = v_isSharedCheck_2032_;
goto v_resetjp_2011_;
}
v_resetjp_2011_:
{
uint8_t v_enabled_2014_; lean_object* v_assignment_2015_; lean_object* v_lazyAssignment_2016_; lean_object* v_trees_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2031_; 
v_enabled_2014_ = lean_ctor_get_uint8(v_infoState_2001_, sizeof(void*)*3);
v_assignment_2015_ = lean_ctor_get(v_infoState_2001_, 0);
v_lazyAssignment_2016_ = lean_ctor_get(v_infoState_2001_, 1);
v_trees_2017_ = lean_ctor_get(v_infoState_2001_, 2);
v_isSharedCheck_2031_ = !lean_is_exclusive(v_infoState_2001_);
if (v_isSharedCheck_2031_ == 0)
{
v___x_2019_ = v_infoState_2001_;
v_isShared_2020_ = v_isSharedCheck_2031_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_trees_2017_);
lean_inc(v_lazyAssignment_2016_);
lean_inc(v_assignment_2015_);
lean_dec(v_infoState_2001_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2031_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2024_; 
v___x_2021_ = lean_box(0);
v___x_2022_ = l_Lean_PersistentArray_push___redArg(v_trees_2017_, v_t_1992_);
if (v_isShared_2020_ == 0)
{
lean_ctor_set(v___x_2019_, 2, v___x_2022_);
v___x_2024_ = v___x_2019_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2030_; 
v_reuseFailAlloc_2030_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2030_, 0, v_assignment_2015_);
lean_ctor_set(v_reuseFailAlloc_2030_, 1, v_lazyAssignment_2016_);
lean_ctor_set(v_reuseFailAlloc_2030_, 2, v___x_2022_);
lean_ctor_set_uint8(v_reuseFailAlloc_2030_, sizeof(void*)*3, v_enabled_2014_);
v___x_2024_ = v_reuseFailAlloc_2030_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2026_; 
if (v_isShared_2013_ == 0)
{
lean_ctor_set(v___x_2012_, 8, v___x_2024_);
v___x_2026_ = v___x_2012_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_env_2002_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v_nextMacroScope_2003_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_ngen_2004_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_auxDeclNGen_2005_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_traceState_2006_);
lean_ctor_set(v_reuseFailAlloc_2029_, 5, v_cache_2007_);
lean_ctor_set(v_reuseFailAlloc_2029_, 6, v_recordedDeps_2008_);
lean_ctor_set(v_reuseFailAlloc_2029_, 7, v_messages_2009_);
lean_ctor_set(v_reuseFailAlloc_2029_, 8, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2029_, 9, v_snapshotTasks_2010_);
v___x_2026_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; uint8_t v_tag_2028_; 
v___x_2027_ = lean_st_ref_put(v___y_1993_, v___x_2026_);
v_tag_2028_ = 0;
struct lean_results_1 _res = {v___x_2021_, v_tag_2028_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_t_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg(v_t_2033_, v___y_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
lean_dec(v___y_2034_);
return v_res_2036_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1(lean_object* v_t_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v___x_2041_; lean_object* v_infoState_2042_; uint8_t v_enabled_2043_; 
v___x_2041_ = lean_st_ref_get(v___y_2039_);
v_infoState_2042_ = lean_ctor_get(v___x_2041_, 8);
lean_inc_ref(v_infoState_2042_);
lean_dec(v___x_2041_);
v_enabled_2043_ = lean_ctor_get_uint8(v_infoState_2042_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2042_);
if (v_enabled_2043_ == 0)
{
lean_object* v___x_2044_; uint8_t v_tag_2045_; 
lean_dec_ref(v_t_2037_);
v___x_2044_ = lean_box(0);
v_tag_2045_ = 0;
struct lean_results_1 _res = {v___x_2044_, v_tag_2045_};
return _res;
}
else
{
lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
v___x_2046_ = lean_unsigned_to_nat(32u);
v___x_2047_ = lean_mk_empty_array_with_capacity(v___x_2046_);
lean_dec_ref(v___x_2047_);
v___x_2048_ = lean_obj_once(&l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1, &l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1_once, _init_l_Lean_Elab_getResetInfoTrees___redArg___lam__0___closed__1);
v___x_2049_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2049_, 0, v_t_2037_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg(v___x_2049_, v___y_2039_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1___boxed(lean_object* v_t_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_){
_start:
{
lean_object* v_res_2056_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1(v_t_2052_, v___y_2053_, v___y_2054_);
v_res_2056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2056_, 0, _res.v0);
}
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
return v_res_2056_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_2057_; lean_object* v___x_2058_; 
v___x_2057_ = lean_obj_once(&l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8, &l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8_once, _init_l_Lean_Elab_ContextInfo_runCoreM___redArg___closed__8);
v___x_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
return v___x_2058_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2059_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_2060_ = lean_unsigned_to_nat(0u);
v___x_2061_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2060_);
lean_ctor_set(v___x_2061_, 1, v___x_2060_);
lean_ctor_set(v___x_2061_, 2, v___x_2060_);
lean_ctor_set(v___x_2061_, 3, v___x_2060_);
lean_ctor_set(v___x_2061_, 4, v___x_2059_);
lean_ctor_set(v___x_2061_, 5, v___x_2059_);
lean_ctor_set(v___x_2061_, 6, v___x_2059_);
lean_ctor_set(v___x_2061_, 7, v___x_2059_);
lean_ctor_set(v___x_2061_, 8, v___x_2059_);
lean_ctor_set(v___x_2061_, 9, v___x_2059_);
lean_ctor_set(v___x_2061_, 10, v___x_2059_);
return v___x_2061_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2062_ = lean_box(1);
v___x_2063_ = lean_obj_once(&l_Lean_Elab_ContextInfo_ppGoals___closed__2, &l_Lean_Elab_ContextInfo_ppGoals___closed__2_once, _init_l_Lean_Elab_ContextInfo_ppGoals___closed__2);
v___x_2064_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_2065_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2064_);
lean_ctor_set(v___x_2065_, 1, v___x_2063_);
lean_ctor_set(v___x_2065_, 2, v___x_2062_);
return v___x_2065_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4(void){
_start:
{
lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2067_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__3));
v___x_2068_ = l_Lean_stringToMessageData(v___x_2067_);
return v___x_2068_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_2070_; lean_object* v___x_2071_; 
v___x_2070_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__5));
v___x_2071_ = l_Lean_stringToMessageData(v___x_2070_);
return v___x_2071_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8(void){
_start:
{
lean_object* v___x_2073_; lean_object* v___x_2074_; 
v___x_2073_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__7));
v___x_2074_ = l_Lean_stringToMessageData(v___x_2073_);
return v___x_2074_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10(void){
_start:
{
lean_object* v___x_2076_; lean_object* v___x_2077_; 
v___x_2076_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__9));
v___x_2077_ = l_Lean_stringToMessageData(v___x_2076_);
return v___x_2077_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12(void){
_start:
{
lean_object* v___x_2079_; lean_object* v___x_2080_; 
v___x_2079_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__11));
v___x_2080_ = l_Lean_stringToMessageData(v___x_2079_);
return v___x_2080_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14(void){
_start:
{
lean_object* v___x_2082_; lean_object* v___x_2083_; 
v___x_2082_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__13));
v___x_2083_ = l_Lean_stringToMessageData(v___x_2082_);
return v___x_2083_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16(void){
_start:
{
lean_object* v___x_2085_; lean_object* v___x_2086_; 
v___x_2085_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__15));
v___x_2086_ = l_Lean_stringToMessageData(v___x_2085_);
return v___x_2086_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18(void){
_start:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; 
v___x_2088_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__17));
v___x_2089_ = l_Lean_stringToMessageData(v___x_2088_);
return v___x_2089_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20(void){
_start:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; 
v___x_2091_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__19));
v___x_2092_ = l_Lean_stringToMessageData(v___x_2091_);
return v___x_2092_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22(void){
_start:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; 
v___x_2094_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__21));
v___x_2095_ = l_Lean_stringToMessageData(v___x_2094_);
return v___x_2095_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24(void){
_start:
{
lean_object* v___x_2097_; lean_object* v___x_2098_; 
v___x_2097_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__23));
v___x_2098_ = l_Lean_stringToMessageData(v___x_2097_);
return v___x_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_2099_, lean_object* v_declHint_2100_, lean_object* v___y_2101_){
_start:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v_env_2105_; uint8_t v___x_2106_; 
v___x_2103_ = lean_box(0);
v___x_2104_ = lean_st_ref_get(v___y_2101_);
v_env_2105_ = lean_ctor_get(v___x_2104_, 0);
lean_inc_ref(v_env_2105_);
lean_dec(v___x_2104_);
v___x_2106_ = l_Lean_Name_isAnonymous(v_declHint_2100_);
if (v___x_2106_ == 0)
{
uint8_t v_isExporting_2107_; 
v_isExporting_2107_ = lean_ctor_get_uint8(v_env_2105_, sizeof(void*)*13);
if (v_isExporting_2107_ == 0)
{
uint8_t v_tag_2108_; 
lean_dec_ref(v_env_2105_);
lean_dec(v_declHint_2100_);
v_tag_2108_ = 0;
struct lean_results_1 _res = {v_msg_2099_, v_tag_2108_};
return _res;
}
else
{
lean_object* v___x_2109_; uint8_t v___x_2110_; 
lean_inc_ref(v_env_2105_);
v___x_2109_ = l_Lean_Environment_setExporting(v_env_2105_, v___x_2106_);
v___x_2110_ = l_Lean_Environment_contains(v___x_2109_, v_declHint_2100_, v_isExporting_2107_);
if (v___x_2110_ == 0)
{
uint8_t v_tag_2111_; 
lean_dec_ref(v___x_2109_);
lean_dec_ref(v_env_2105_);
lean_dec(v_declHint_2100_);
v_tag_2111_ = 0;
struct lean_results_1 _res = {v_msg_2099_, v_tag_2111_};
return _res;
}
else
{
lean_object* v___x_2112_; lean_object* v___x_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v_c_2117_; lean_object* v___x_2118_; 
v___x_2112_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2113_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2);
v___x_2114_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2109_);
v___x_2115_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2115_, 0, v___x_2109_);
lean_ctor_set(v___x_2115_, 1, v___x_2112_);
lean_ctor_set(v___x_2115_, 2, v___x_2113_);
lean_ctor_set(v___x_2115_, 3, v___x_2114_);
lean_inc(v_declHint_2100_);
v___x_2116_ = l_Lean_MessageData_ofConstName(v_declHint_2100_, v___x_2106_);
v_c_2117_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2117_, 0, v___x_2115_);
lean_ctor_set(v_c_2117_, 1, v___x_2116_);
v___x_2118_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2109_, v_declHint_2100_);
lean_dec_ref(v___x_2109_);
if (!lean_is_scalar(v___x_2118_))
{
lean_object* v_val_2126_; lean_object* v___x_2127_; lean_object* v_modules_2128_; lean_object* v_moduleNames_2129_; lean_object* v_mod_2130_; uint8_t v___x_2143_; 
v_val_2126_ = lean_ctor_get(v___x_2118_, 0);
lean_inc(v_val_2126_);
lean_dec_ref_known(v___x_2118_, 1);
v___x_2127_ = l_Lean_Environment_header(v_env_2105_);
lean_dec_ref(v_env_2105_);
v_modules_2128_ = lean_ctor_get(v___x_2127_, 3);
lean_inc_ref(v_modules_2128_);
v_moduleNames_2129_ = lean_ctor_get(v___x_2127_, 4);
lean_inc_ref(v_moduleNames_2129_);
lean_dec_ref(v___x_2127_);
v_mod_2130_ = lean_array_get(v___x_2103_, v_moduleNames_2129_, v_val_2126_);
lean_dec_ref(v_moduleNames_2129_);
v___x_2143_ = l_Lean_isPrivateName(v_declHint_2100_);
lean_dec(v_declHint_2100_);
if (v___x_2143_ == 0)
{
lean_object* v___x_2144_; uint8_t v___x_2145_; 
v___x_2144_ = lean_array_get_size(v_modules_2128_);
v___x_2145_ = lean_nat_dec_lt(v_val_2126_, v___x_2144_);
if (v___x_2145_ == 0)
{
lean_dec_ref(v_modules_2128_);
lean_dec(v_val_2126_);
goto v___jp_2131_;
}
else
{
lean_object* v___x_2146_; lean_object* v_toImport_2147_; uint8_t v_isExported_2148_; 
v___x_2146_ = lean_array_fget(v_modules_2128_, v_val_2126_);
lean_dec(v_val_2126_);
lean_dec_ref(v_modules_2128_);
v_toImport_2147_ = lean_ctor_get(v___x_2146_, 0);
lean_inc_ref(v_toImport_2147_);
lean_dec(v___x_2146_);
v_isExported_2148_ = lean_ctor_get_uint8(v_toImport_2147_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2147_);
if (v_isExported_2148_ == 0)
{
goto v___jp_2131_;
}
else
{
lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; uint8_t v_tag_2162_; 
v___x_2149_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__14);
v___x_2150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2150_, 0, v___x_2149_);
lean_ctor_set(v___x_2150_, 1, v_c_2117_);
v___x_2151_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__16);
v___x_2152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2150_);
lean_ctor_set(v___x_2152_, 1, v___x_2151_);
v___x_2153_ = l_Lean_MessageData_ofName(v_mod_2130_);
lean_inc_ref(v___x_2153_);
v___x_2154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2152_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
v___x_2155_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__18);
v___x_2156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2154_);
lean_ctor_set(v___x_2156_, 1, v___x_2155_);
v___x_2157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2157_, 0, v___x_2156_);
lean_ctor_set(v___x_2157_, 1, v___x_2153_);
v___x_2158_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__20);
v___x_2159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2157_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = l_Lean_MessageData_note(v___x_2159_);
v___x_2161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2161_, 0, v_msg_2099_);
lean_ctor_set(v___x_2161_, 1, v___x_2160_);
v_tag_2162_ = 0;
struct lean_results_1 _res = {v___x_2161_, v_tag_2162_};
return _res;
}
}
}
else
{
lean_object* v___x_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; uint8_t v_tag_2173_; 
lean_dec_ref(v_modules_2128_);
lean_dec(v_val_2126_);
v___x_2163_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_2164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2163_);
lean_ctor_set(v___x_2164_, 1, v_c_2117_);
v___x_2165_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__22);
v___x_2166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2166_, 0, v___x_2164_);
lean_ctor_set(v___x_2166_, 1, v___x_2165_);
v___x_2167_ = l_Lean_MessageData_ofName(v_mod_2130_);
v___x_2168_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2168_, 0, v___x_2166_);
lean_ctor_set(v___x_2168_, 1, v___x_2167_);
v___x_2169_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__24);
v___x_2170_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2168_);
lean_ctor_set(v___x_2170_, 1, v___x_2169_);
v___x_2171_ = l_Lean_MessageData_note(v___x_2170_);
v___x_2172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2172_, 0, v_msg_2099_);
lean_ctor_set(v___x_2172_, 1, v___x_2171_);
v_tag_2173_ = 0;
struct lean_results_1 _res = {v___x_2172_, v_tag_2173_};
return _res;
}
v___jp_2131_:
{
lean_object* v___x_2132_; lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; lean_object* v___x_2137_; lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; uint8_t v_tag_2142_; 
v___x_2132_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__8);
v___x_2133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2133_, 0, v___x_2132_);
lean_ctor_set(v___x_2133_, 1, v_c_2117_);
v___x_2134_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__10);
v___x_2135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2135_, 0, v___x_2133_);
lean_ctor_set(v___x_2135_, 1, v___x_2134_);
v___x_2136_ = l_Lean_MessageData_ofName(v_mod_2130_);
v___x_2137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2137_, 0, v___x_2135_);
lean_ctor_set(v___x_2137_, 1, v___x_2136_);
v___x_2138_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__12);
v___x_2139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2139_, 0, v___x_2137_);
lean_ctor_set(v___x_2139_, 1, v___x_2138_);
v___x_2140_ = l_Lean_MessageData_note(v___x_2139_);
v___x_2141_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2141_, 0, v_msg_2099_);
lean_ctor_set(v___x_2141_, 1, v___x_2140_);
v_tag_2142_ = 0;
struct lean_results_1 _res = {v___x_2141_, v_tag_2142_};
return _res;
}
}
else
{
lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; uint8_t v_tag_2125_; 
lean_dec_ref(v_env_2105_);
lean_dec(v_declHint_2100_);
v___x_2119_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_2120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2119_);
lean_ctor_set(v___x_2120_, 1, v_c_2117_);
v___x_2121_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__6);
v___x_2122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2122_, 0, v___x_2120_);
lean_ctor_set(v___x_2122_, 1, v___x_2121_);
v___x_2123_ = l_Lean_MessageData_note(v___x_2122_);
v___x_2124_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2124_, 0, v_msg_2099_);
lean_ctor_set(v___x_2124_, 1, v___x_2123_);
v_tag_2125_ = 0;
struct lean_results_1 _res = {v___x_2124_, v_tag_2125_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2174_; 
lean_dec_ref(v_env_2105_);
lean_dec(v_declHint_2100_);
v_tag_2174_ = 0;
struct lean_results_1 _res = {v_msg_2099_, v_tag_2174_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_2175_, lean_object* v_declHint_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_2175_, v_declHint_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
return v_res_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(lean_object* v_msg_2180_, lean_object* v_declHint_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_){
_start:
{
lean_object* v___y_2185_; uint8_t v___y_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; uint8_t v_tag_2189_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_2180_, v_declHint_2181_, v___y_2183_);
v___y_2185_ = _res.v0;
v___y_2186_ = _res.v1;
}
v___x_2187_ = l_Lean_unknownIdentifierMessageTag;
v___x_2188_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2188_, 0, v___x_2187_);
lean_ctor_set(v___x_2188_, 1, v___y_2185_);
v_tag_2189_ = 0;
struct lean_results_1 _res = {v___x_2188_, v_tag_2189_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8___boxed(lean_object* v_msg_2190_, lean_object* v_declHint_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_){
_start:
{
lean_object* v_res_2195_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(v_msg_2190_, v_declHint_2191_, v___y_2192_, v___y_2193_);
v_res_2195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2195_, 0, _res.v0);
}
lean_dec(v___y_2193_);
lean_dec_ref(v___y_2192_);
return v_res_2195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12(lean_object* v_msgData_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_){
_start:
{
lean_object* v___x_2200_; lean_object* v_toCold_2201_; lean_object* v_env_2202_; lean_object* v_options_2203_; uint8_t v___x_2204_; lean_object* v_env_2205_; lean_object* v___x_2206_; lean_object* v___x_2207_; lean_object* v___x_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; uint8_t v_tag_2212_; 
v___x_2200_ = lean_st_ref_get(v___y_2198_);
v_toCold_2201_ = lean_ctor_get(v___y_2197_, 0);
v_env_2202_ = lean_ctor_get(v___x_2200_, 0);
lean_inc_ref(v_env_2202_);
lean_dec(v___x_2200_);
v_options_2203_ = lean_ctor_get(v_toCold_2201_, 2);
v___x_2204_ = 0;
v_env_2205_ = l_Lean_Environment_setRecordingDeps(v_env_2202_, v___x_2204_);
v___x_2206_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_2207_ = lean_unsigned_to_nat(32u);
v___x_2208_ = lean_mk_empty_array_with_capacity(v___x_2207_);
lean_dec_ref(v___x_2208_);
v___x_2209_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg___closed__2);
lean_inc_ref(v_options_2203_);
v___x_2210_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2210_, 0, v_env_2205_);
lean_ctor_set(v___x_2210_, 1, v___x_2206_);
lean_ctor_set(v___x_2210_, 2, v___x_2209_);
lean_ctor_set(v___x_2210_, 3, v_options_2203_);
v___x_2211_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2210_);
lean_ctor_set(v___x_2211_, 1, v_msgData_2196_);
v_tag_2212_ = 0;
struct lean_results_1 _res = {v___x_2211_, v_tag_2212_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12___boxed(lean_object* v_msgData_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_){
_start:
{
lean_object* v_res_2217_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12(v_msgData_2213_, v___y_2214_, v___y_2215_);
v_res_2217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2217_, 0, _res.v0);
}
lean_dec(v___y_2215_);
lean_dec_ref(v___y_2214_);
return v_res_2217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg(lean_object* v_msg_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_){
_start:
{
lean_object* v_ref_2222_; lean_object* v___y_2223_; uint8_t v___y_2224_; lean_object* v___x_2225_; uint8_t v_tag_2226_; 
v_ref_2222_ = lean_ctor_get(v___y_2219_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11_spec__12(v_msg_2218_, v___y_2219_, v___y_2220_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
lean_inc(v_ref_2222_);
v___x_2225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2225_, 0, v_ref_2222_);
lean_ctor_set(v___x_2225_, 1, v___y_2223_);
v_tag_2226_ = 1;
struct lean_results_1 _res = {v___x_2225_, v_tag_2226_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_msg_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_){
_start:
{
lean_object* v_res_2231_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg(v_msg_2227_, v___y_2228_, v___y_2229_);
v_res_2231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2231_, 0, _res.v0);
}
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
return v_res_2231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg(lean_object* v_ref_2232_, lean_object* v_msg_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v_toCold_2237_; lean_object* v_currRecDepth_2238_; lean_object* v_ref_2239_; uint16_t v_optionFlags_2240_; uint8_t v_suppressElabErrors_2241_; uint8_t v_checkDeprecated_2242_; uint8_t v_isRecordingDeps_2243_; lean_object* v_ref_2244_; lean_object* v___x_2245_; lean_object* v___y_2246_; uint8_t v___y_2247_; 
v_toCold_2237_ = lean_ctor_get(v___y_2234_, 0);
v_currRecDepth_2238_ = lean_ctor_get(v___y_2234_, 1);
v_ref_2239_ = lean_ctor_get(v___y_2234_, 2);
v_optionFlags_2240_ = lean_ctor_get_uint16(v___y_2234_, sizeof(void*)*3);
v_suppressElabErrors_2241_ = lean_ctor_get_uint8(v___y_2234_, sizeof(void*)*3 + 2);
v_checkDeprecated_2242_ = lean_ctor_get_uint8(v___y_2234_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2243_ = lean_ctor_get_uint8(v___y_2234_, sizeof(void*)*3 + 4);
v_ref_2244_ = l_Lean_replaceRef(v_ref_2232_, v_ref_2239_);
lean_inc(v_currRecDepth_2238_);
lean_inc_ref(v_toCold_2237_);
v___x_2245_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2245_, 0, v_toCold_2237_);
lean_ctor_set(v___x_2245_, 1, v_currRecDepth_2238_);
lean_ctor_set(v___x_2245_, 2, v_ref_2244_);
lean_ctor_set_uint16(v___x_2245_, sizeof(void*)*3, v_optionFlags_2240_);
lean_ctor_set_uint8(v___x_2245_, sizeof(void*)*3 + 2, v_suppressElabErrors_2241_);
lean_ctor_set_uint8(v___x_2245_, sizeof(void*)*3 + 3, v_checkDeprecated_2242_);
lean_ctor_set_uint8(v___x_2245_, sizeof(void*)*3 + 4, v_isRecordingDeps_2243_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg(v_msg_2233_, v___x_2245_, v___y_2235_);
v___y_2246_ = _res.v0;
v___y_2247_ = _res.v1;
}
lean_dec_ref_known(v___x_2245_, 3);
struct lean_results_1 _res = {v___y_2246_, v___y_2247_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg___boxed(lean_object* v_ref_2248_, lean_object* v_msg_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v_res_2253_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg(v_ref_2248_, v_msg_2249_, v___y_2250_, v___y_2251_);
v_res_2253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2253_, 0, _res.v0);
}
lean_dec(v___y_2251_);
lean_dec_ref(v___y_2250_);
lean_dec(v_ref_2248_);
return v_res_2253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(lean_object* v_ref_2254_, lean_object* v_msg_2255_, lean_object* v_declHint_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_){
_start:
{
lean_object* v___y_2260_; uint8_t v___y_2261_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8(v_msg_2255_, v_declHint_2256_, v___y_2257_, v___y_2258_);
v___y_2260_ = _res.v0;
v___y_2261_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg(v_ref_2254_, v___y_2260_, v___y_2257_, v___y_2258_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg___boxed(lean_object* v_ref_2264_, lean_object* v_msg_2265_, lean_object* v_declHint_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
lean_object* v_res_2270_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_2264_, v_msg_2265_, v_declHint_2266_, v___y_2267_, v___y_2268_);
v_res_2270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2270_, 0, _res.v0);
}
lean_dec(v___y_2268_);
lean_dec_ref(v___y_2267_);
lean_dec(v_ref_2264_);
return v_res_2270_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2272_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__0));
v___x_2273_ = l_Lean_stringToMessageData(v___x_2272_);
return v___x_2273_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2275_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__2));
v___x_2276_ = l_Lean_stringToMessageData(v___x_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v_ref_2277_, lean_object* v_constName_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_){
_start:
{
lean_object* v___x_2282_; uint8_t v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
v___x_2282_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__1);
v___x_2283_ = 0;
lean_inc(v_constName_2278_);
v___x_2284_ = l_Lean_MessageData_ofConstName(v_constName_2278_, v___x_2283_);
v___x_2285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2285_, 0, v___x_2282_);
lean_ctor_set(v___x_2285_, 1, v___x_2284_);
v___x_2286_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___closed__3);
v___x_2287_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2287_, 0, v___x_2285_);
lean_ctor_set(v___x_2287_, 1, v___x_2286_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_2277_, v___x_2287_, v_constName_2278_, v___y_2279_, v___y_2280_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_ref_2290_, lean_object* v_constName_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_, lean_object* v___y_2294_){
_start:
{
lean_object* v_res_2295_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_2290_, v_constName_2291_, v___y_2292_, v___y_2293_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec(v___y_2293_);
lean_dec_ref(v___y_2292_);
lean_dec(v_ref_2290_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_constName_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_){
_start:
{
lean_object* v_ref_2300_; 
v_ref_2300_ = lean_ctor_get(v___y_2297_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_2300_, v_constName_2296_, v___y_2297_, v___y_2298_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_constName_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_){
_start:
{
lean_object* v_res_2307_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_2303_, v___y_2304_, v___y_2305_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
return v_res_2307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1(lean_object* v_constName_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v___x_2312_; lean_object* v_env_2313_; uint8_t v___x_2314_; lean_object* v___x_2315_; 
v___x_2312_ = lean_st_ref_get(v___y_2310_);
v_env_2313_ = lean_ctor_get(v___x_2312_, 0);
lean_inc_ref(v_env_2313_);
lean_dec(v___x_2312_);
v___x_2314_ = 0;
v___x_2315_ = l_Lean_Environment_findConstVal_x3f(v_env_2313_, v_constName_2308_, v___x_2314_);
lean_dec_ref(v_env_2313_);
if (!lean_is_scalar(v___x_2315_))
{
lean_object* v_val_2318_; uint8_t v_tag_2319_; 
lean_dec(v_constName_2308_);
v_val_2318_ = lean_ctor_get(v___x_2315_, 0);
lean_inc(v_val_2318_);
lean_dec_ref_known(v___x_2315_, 1);
v_tag_2319_ = 0;
struct lean_results_1 _res = {v_val_2318_, v_tag_2319_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_2308_, v___y_2309_, v___y_2310_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1___boxed(lean_object* v_constName_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
lean_object* v_res_2324_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1(v_constName_2320_, v___y_2321_, v___y_2322_);
v_res_2324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2324_, 0, _res.v0);
}
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
return v_res_2324_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__2(lean_object* v_a_2325_, lean_object* v_a_2326_){
_start:
{
if (!lean_is_scalar(v_a_2325_))
{
lean_object* v_head_2328_; lean_object* v_tail_2329_; lean_object* v___x_2331_; uint8_t v_isShared_2332_; uint8_t v_isSharedCheck_2338_; 
v_head_2328_ = lean_ctor_get(v_a_2325_, 0);
v_tail_2329_ = lean_ctor_get(v_a_2325_, 1);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_a_2325_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2331_ = v_a_2325_;
v_isShared_2332_ = v_isSharedCheck_2338_;
goto v_resetjp_2330_;
}
else
{
lean_inc(v_tail_2329_);
lean_inc(v_head_2328_);
lean_dec(v_a_2325_);
v___x_2331_ = lean_box(0);
v_isShared_2332_ = v_isSharedCheck_2338_;
goto v_resetjp_2330_;
}
v_resetjp_2330_:
{
lean_object* v___x_2333_; lean_object* v___x_2335_; 
v___x_2333_ = l_Lean_mkLevelParam(v_head_2328_);
if (v_isShared_2332_ == 0)
{
lean_ctor_set(v___x_2331_, 1, v_a_2326_);
lean_ctor_set(v___x_2331_, 0, v___x_2333_);
v___x_2335_ = v___x_2331_;
goto v_reusejp_2334_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2333_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_a_2326_);
v___x_2335_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2334_;
}
v_reusejp_2334_:
{
v_a_2325_ = v_tail_2329_;
v_a_2326_ = v___x_2335_;
goto _start;
}
}
}
else
{
lean_object* v___x_2327_; 
v___x_2327_ = l_List_reverse___redArg(v_a_2326_);
return v___x_2327_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0(lean_object* v_constName_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_){
_start:
{
lean_object* v___y_2343_; uint8_t v___y_2344_; 
lean_inc(v_constName_2339_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1(v_constName_2339_, v___y_2340_, v___y_2341_);
v___y_2343_ = _res.v0;
v___y_2344_ = _res.v1;
}
if (v___y_2344_ == 0)
{
lean_object* v_levelParams_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; uint8_t v_tag_2349_; 
v_levelParams_2345_ = lean_ctor_get(v___y_2343_, 1);
lean_inc(v_levelParams_2345_);
lean_dec(v___y_2343_);
v___x_2346_ = lean_box(0);
v___x_2347_ = l_List_mapTR_loop___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__2(v_levelParams_2345_, v___x_2346_);
v___x_2348_ = l_Lean_mkConst(v_constName_2339_, v___x_2347_);
v_tag_2349_ = 0;
struct lean_results_1 _res = {v___x_2348_, v_tag_2349_};
return _res;
}
else
{
uint8_t v_tag_2350_; 
lean_dec(v_constName_2339_);
v_tag_2350_ = 1;
struct lean_results_1 _res = {v___y_2343_, v_tag_2350_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0___boxed(lean_object* v_constName_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_){
_start:
{
lean_object* v_res_2355_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0(v_constName_2351_, v___y_2352_, v___y_2353_);
v_res_2355_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2355_, 0, _res.v0);
}
lean_dec(v___y_2353_);
lean_dec_ref(v___y_2352_);
return v_res_2355_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(lean_object* v_stx_2356_, lean_object* v_n_2357_, lean_object* v_expectedType_x3f_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_){
_start:
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
{
struct lean_results_1 _res = l_Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0(v_n_2357_, v___y_2359_, v___y_2360_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; uint8_t v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; 
v___x_2364_ = lean_box(0);
v___x_2365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2364_);
lean_ctor_set(v___x_2365_, 1, v_stx_2356_);
v___x_2366_ = l_Lean_LocalContext_empty;
v___x_2367_ = 0;
v___x_2368_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2368_, 0, v___x_2365_);
lean_ctor_set(v___x_2368_, 1, v___x_2366_);
lean_ctor_set(v___x_2368_, 2, v_expectedType_x3f_2358_);
lean_ctor_set(v___x_2368_, 3, v___y_2362_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*4, v___x_2367_);
lean_ctor_set_uint8(v___x_2368_, sizeof(void*)*4 + 1, v___x_2367_);
v___x_2369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2369_, 0, v___x_2368_);
return l_Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1(v___x_2369_, v___y_2359_, v___y_2360_);
}
else
{
uint8_t v_tag_2372_; 
lean_dec(v_expectedType_x3f_2358_);
lean_dec(v_stx_2356_);
v_tag_2372_ = 1;
struct lean_results_1 _res = {v___y_2362_, v_tag_2372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0___boxed(lean_object* v_stx_2373_, lean_object* v_n_2374_, lean_object* v_expectedType_x3f_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v_res_2379_; 
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(v_stx_2373_, v_n_2374_, v_expectedType_x3f_2375_, v___y_2376_, v___y_2377_);
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
return v_res_2379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object* v_id_2380_, lean_object* v_expectedType_x3f_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_){
_start:
{
lean_object* v___y_2385_; uint8_t v___y_2386_; 
lean_inc(v_id_2380_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalConstNoOverload(v_id_2380_, v_a_2382_, v_a_2383_);
v___y_2385_ = _res.v0;
v___y_2386_ = _res.v1;
}
if (v___y_2386_ == 0)
{
lean_object* v___x_2387_; lean_object* v_infoState_2388_; uint8_t v_enabled_2389_; 
v___x_2387_ = lean_st_ref_get(v_a_2383_);
v_infoState_2388_ = lean_ctor_get(v___x_2387_, 8);
lean_inc_ref(v_infoState_2388_);
lean_dec(v___x_2387_);
v_enabled_2389_ = lean_ctor_get_uint8(v_infoState_2388_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2388_);
if (v_enabled_2389_ == 0)
{
uint8_t v_tag_2390_; 
lean_dec(v_expectedType_x3f_2381_);
lean_dec(v_id_2380_);
v_tag_2390_ = 0;
struct lean_results_1 _res = {v___y_2385_, v_tag_2390_};
return _res;
}
else
{
lean_object* v___y_2391_; uint8_t v___y_2392_; 
lean_inc(v___y_2385_);
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(v_id_2380_, v___y_2385_, v_expectedType_x3f_2381_, v_a_2382_, v_a_2383_);
v___y_2391_ = _res.v0;
v___y_2392_ = _res.v1;
}
if (v___y_2392_ == 0)
{
uint8_t v_tag_2393_; 
lean_dec(v___y_2391_);
v_tag_2393_ = 0;
struct lean_results_1 _res = {v___y_2385_, v_tag_2393_};
return _res;
}
else
{
uint8_t v_tag_2394_; 
lean_dec(v___y_2385_);
v_tag_2394_ = 1;
struct lean_results_1 _res = {v___y_2391_, v_tag_2394_};
return _res;
}
}
}
else
{
lean_dec(v_expectedType_x3f_2381_);
lean_dec(v_id_2380_);
struct lean_results_1 _res = {v___y_2385_, v___y_2386_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo___boxed(lean_object* v_id_2395_, lean_object* v_expectedType_x3f_2396_, lean_object* v_a_2397_, lean_object* v_a_2398_, lean_object* v_a_2399_){
_start:
{
lean_object* v_res_2400_; 
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_id_2395_, v_expectedType_x3f_2396_, v_a_2397_, v_a_2398_);
v_res_2400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2400_, 0, _res.v0);
}
lean_dec(v_a_2398_);
lean_dec_ref(v_a_2397_);
return v_res_2400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4(lean_object* v_t_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_){
_start:
{
return l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___redArg(v_t_2401_, v___y_2403_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4___boxed(lean_object* v_t_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
lean_object* v_res_2411_; 
{
struct lean_results_1 _res = l_Lean_Elab_pushInfoTree___at___00Lean_Elab_pushInfoLeaf___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__1_spec__4(v_t_2407_, v___y_2408_, v___y_2409_);
v_res_2411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2411_, 0, _res.v0);
}
lean_dec(v___y_2409_);
lean_dec_ref(v___y_2408_);
return v_res_2411_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2412_, lean_object* v_constName_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___redArg(v_constName_2413_, v___y_2414_, v___y_2415_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2419_, lean_object* v_constName_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v_res_2424_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2419_, v_constName_2420_, v___y_2421_, v___y_2422_);
v_res_2424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2424_, 0, _res.v0);
}
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
return v_res_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b1_2425_, lean_object* v_ref_2426_, lean_object* v_constName_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___redArg(v_ref_2426_, v_constName_2427_, v___y_2428_, v___y_2429_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b1_2433_, lean_object* v_ref_2434_, lean_object* v_constName_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_){
_start:
{
lean_object* v_res_2439_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5(v_00_u03b1_2433_, v_ref_2434_, v_constName_2435_, v___y_2436_, v___y_2437_);
v_res_2439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2439_, 0, _res.v0);
}
lean_dec(v___y_2437_);
lean_dec_ref(v___y_2436_);
lean_dec(v_ref_2434_);
return v_res_2439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(lean_object* v_00_u03b1_2440_, lean_object* v_ref_2441_, lean_object* v_msg_2442_, lean_object* v_declHint_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___redArg(v_ref_2441_, v_msg_2442_, v_declHint_2443_, v___y_2444_, v___y_2445_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2449_, lean_object* v_ref_2450_, lean_object* v_msg_2451_, lean_object* v_declHint_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
lean_object* v_res_2456_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7(v_00_u03b1_2449_, v_ref_2450_, v_msg_2451_, v_declHint_2452_, v___y_2453_, v___y_2454_);
v_res_2456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2456_, 0, _res.v0);
}
lean_dec(v___y_2454_);
lean_dec_ref(v___y_2453_);
lean_dec(v_ref_2450_);
return v_res_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(lean_object* v_msg_2457_, lean_object* v_declHint_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___redArg(v_msg_2457_, v_declHint_2458_, v___y_2460_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_2464_, lean_object* v_declHint_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
lean_object* v_res_2469_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__8_spec__9(v_msg_2464_, v_declHint_2465_, v___y_2466_, v___y_2467_);
v_res_2469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2469_, 0, _res.v0);
}
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
return v_res_2469_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9(lean_object* v_00_u03b1_2470_, lean_object* v_ref_2471_, lean_object* v_msg_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___redArg(v_ref_2471_, v_msg_2472_, v___y_2473_, v___y_2474_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2478_, lean_object* v_ref_2479_, lean_object* v_msg_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_){
_start:
{
lean_object* v_res_2484_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9(v_00_u03b1_2478_, v_ref_2479_, v_msg_2480_, v___y_2481_, v___y_2482_);
v_res_2484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2484_, 0, _res.v0);
}
lean_dec(v___y_2482_);
lean_dec_ref(v___y_2481_);
lean_dec(v_ref_2479_);
return v_res_2484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_2485_, lean_object* v_msg_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___redArg(v_msg_2486_, v___y_2487_, v___y_2488_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_2492_, lean_object* v_msg_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v_res_2497_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0_spec__0_spec__1_spec__2_spec__5_spec__7_spec__9_spec__11(v_00_u03b1_2492_, v_msg_2493_, v___y_2494_, v___y_2495_);
v_res_2497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2497_, 0, _res.v0);
}
lean_dec(v___y_2495_);
lean_dec_ref(v___y_2494_);
return v_res_2497_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg(lean_object* v_id_2498_, lean_object* v_expectedType_x3f_2499_, lean_object* v_as_x27_2500_, lean_object* v_b_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_){
_start:
{
if (!lean_is_scalar(v_as_x27_2500_))
{
lean_object* v_head_2506_; lean_object* v_tail_2507_; lean_object* v___x_2508_; lean_object* v___y_2509_; uint8_t v___y_2510_; 
v_head_2506_ = lean_ctor_get(v_as_x27_2500_, 0);
v_tail_2507_ = lean_ctor_get(v_as_x27_2500_, 1);
v___x_2508_ = lean_box(0);
lean_inc(v_expectedType_x3f_2499_);
lean_inc(v_head_2506_);
lean_inc(v_id_2498_);
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(v_id_2498_, v_head_2506_, v_expectedType_x3f_2499_, v___y_2502_, v___y_2503_);
v___y_2509_ = _res.v0;
v___y_2510_ = _res.v1;
}
if (v___y_2510_ == 0)
{
lean_dec(v___y_2509_);
v_as_x27_2500_ = v_tail_2507_;
v_b_2501_ = v___x_2508_;
goto _start;
}
else
{
lean_dec(v_expectedType_x3f_2499_);
lean_dec(v_id_2498_);
struct lean_results_1 _res = {v___y_2509_, v___y_2510_};
return _res;
}
}
else
{
uint8_t v_tag_2505_; 
lean_dec(v_expectedType_x3f_2499_);
lean_dec(v_id_2498_);
v_tag_2505_ = 0;
struct lean_results_1 _res = {v_b_2501_, v_tag_2505_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg___boxed(lean_object* v_id_2513_, lean_object* v_expectedType_x3f_2514_, lean_object* v_as_x27_2515_, lean_object* v_b_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v_res_2520_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg(v_id_2513_, v_expectedType_x3f_2514_, v_as_x27_2515_, v_b_2516_, v___y_2517_, v___y_2518_);
v_res_2520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2520_, 0, _res.v0);
}
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v_as_x27_2515_);
return v_res_2520_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalConstWithInfos(lean_object* v_id_2521_, lean_object* v_expectedType_x3f_2522_, lean_object* v_a_2523_, lean_object* v_a_2524_){
_start:
{
lean_object* v___y_2526_; uint8_t v___y_2527_; 
lean_inc(v_id_2521_);
{
struct lean_results_1 _res = l_Lean_realizeGlobalConst(v_id_2521_, v_a_2523_, v_a_2524_);
v___y_2526_ = _res.v0;
v___y_2527_ = _res.v1;
}
if (v___y_2527_ == 0)
{
lean_object* v___x_2528_; lean_object* v_infoState_2529_; uint8_t v_enabled_2530_; 
v___x_2528_ = lean_st_ref_get(v_a_2524_);
v_infoState_2529_ = lean_ctor_get(v___x_2528_, 8);
lean_inc_ref(v_infoState_2529_);
lean_dec(v___x_2528_);
v_enabled_2530_ = lean_ctor_get_uint8(v_infoState_2529_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2529_);
if (v_enabled_2530_ == 0)
{
uint8_t v_tag_2531_; 
lean_dec(v_expectedType_x3f_2522_);
lean_dec(v_id_2521_);
v_tag_2531_ = 0;
struct lean_results_1 _res = {v___y_2526_, v_tag_2531_};
return _res;
}
else
{
lean_object* v___x_2532_; lean_object* v___y_2533_; uint8_t v___y_2534_; 
v___x_2532_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg(v_id_2521_, v_expectedType_x3f_2522_, v___y_2526_, v___x_2532_, v_a_2523_, v_a_2524_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
if (v___y_2534_ == 0)
{
uint8_t v_tag_2535_; 
lean_dec(v___y_2533_);
v_tag_2535_ = 0;
struct lean_results_1 _res = {v___y_2526_, v_tag_2535_};
return _res;
}
else
{
uint8_t v_tag_2536_; 
lean_dec(v___y_2526_);
v_tag_2536_ = 1;
struct lean_results_1 _res = {v___y_2533_, v_tag_2536_};
return _res;
}
}
}
else
{
lean_dec(v_expectedType_x3f_2522_);
lean_dec(v_id_2521_);
struct lean_results_1 _res = {v___y_2526_, v___y_2527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalConstWithInfos___boxed(lean_object* v_id_2537_, lean_object* v_expectedType_x3f_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_){
_start:
{
lean_object* v_res_2542_; 
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalConstWithInfos(v_id_2537_, v_expectedType_x3f_2538_, v_a_2539_, v_a_2540_);
v_res_2542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2542_, 0, _res.v0);
}
lean_dec(v_a_2540_);
lean_dec_ref(v_a_2539_);
return v_res_2542_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0(lean_object* v_id_2543_, lean_object* v_expectedType_x3f_2544_, lean_object* v_as_2545_, lean_object* v_as_x27_2546_, lean_object* v_b_2547_, lean_object* v_a_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___redArg(v_id_2543_, v_expectedType_x3f_2544_, v_as_x27_2546_, v_b_2547_, v___y_2549_, v___y_2550_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0___boxed(lean_object* v_id_2554_, lean_object* v_expectedType_x3f_2555_, lean_object* v_as_2556_, lean_object* v_as_x27_2557_, lean_object* v_b_2558_, lean_object* v_a_2559_, lean_object* v___y_2560_, lean_object* v___y_2561_, lean_object* v___y_2562_){
_start:
{
lean_object* v_res_2563_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalConstWithInfos_spec__0(v_id_2554_, v_expectedType_x3f_2555_, v_as_2556_, v_as_x27_2557_, v_b_2558_, v_a_2559_, v___y_2560_, v___y_2561_);
v_res_2563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2563_, 0, _res.v0);
}
lean_dec(v___y_2561_);
lean_dec_ref(v___y_2560_);
lean_dec(v_as_x27_2557_);
lean_dec(v_as_2556_);
return v_res_2563_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg(lean_object* v_ref_2564_, lean_object* v_as_x27_2565_, lean_object* v_b_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
if (!lean_is_scalar(v_as_x27_2565_))
{
lean_object* v_head_2571_; lean_object* v_tail_2572_; lean_object* v_fst_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___y_2576_; uint8_t v___y_2577_; 
v_head_2571_ = lean_ctor_get(v_as_x27_2565_, 0);
v_tail_2572_ = lean_ctor_get(v_as_x27_2565_, 1);
v_fst_2573_ = lean_ctor_get(v_head_2571_, 0);
v___x_2574_ = lean_box(0);
v___x_2575_ = lean_box(0);
lean_inc(v_fst_2573_);
lean_inc(v_ref_2564_);
{
struct lean_results_1 _res = l_Lean_Elab_addConstInfo___at___00Lean_Elab_realizeGlobalConstNoOverloadWithInfo_spec__0(v_ref_2564_, v_fst_2573_, v___x_2575_, v___y_2567_, v___y_2568_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
lean_dec(v___y_2576_);
v_as_x27_2565_ = v_tail_2572_;
v_b_2566_ = v___x_2574_;
goto _start;
}
else
{
lean_dec(v_ref_2564_);
struct lean_results_1 _res = {v___y_2576_, v___y_2577_};
return _res;
}
}
else
{
uint8_t v_tag_2570_; 
lean_dec(v_ref_2564_);
v_tag_2570_ = 0;
struct lean_results_1 _res = {v_b_2566_, v_tag_2570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg___boxed(lean_object* v_ref_2580_, lean_object* v_as_x27_2581_, lean_object* v_b_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_){
_start:
{
lean_object* v_res_2586_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg(v_ref_2580_, v_as_x27_2581_, v_b_2582_, v___y_2583_, v___y_2584_);
v_res_2586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2586_, 0, _res.v0);
}
lean_dec(v___y_2584_);
lean_dec_ref(v___y_2583_);
lean_dec(v_as_x27_2581_);
return v_res_2586_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_realizeGlobalNameWithInfos(lean_object* v_ref_2587_, lean_object* v_id_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_){
_start:
{
lean_object* v___y_2592_; uint8_t v___y_2593_; 
{
struct lean_results_1 _res = l_Lean_realizeGlobalName(v_id_2588_, v_a_2589_, v_a_2590_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
lean_object* v___x_2594_; lean_object* v_infoState_2595_; uint8_t v_enabled_2596_; 
v___x_2594_ = lean_st_ref_get(v_a_2590_);
v_infoState_2595_ = lean_ctor_get(v___x_2594_, 8);
lean_inc_ref(v_infoState_2595_);
lean_dec(v___x_2594_);
v_enabled_2596_ = lean_ctor_get_uint8(v_infoState_2595_, sizeof(void*)*3);
lean_dec_ref(v_infoState_2595_);
if (v_enabled_2596_ == 0)
{
uint8_t v_tag_2597_; 
lean_dec(v_ref_2587_);
v_tag_2597_ = 0;
struct lean_results_1 _res = {v___y_2592_, v_tag_2597_};
return _res;
}
else
{
lean_object* v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v___x_2598_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg(v_ref_2587_, v___y_2592_, v___x_2598_, v_a_2589_, v_a_2590_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
uint8_t v_tag_2601_; 
lean_dec(v___y_2599_);
v_tag_2601_ = 0;
struct lean_results_1 _res = {v___y_2592_, v_tag_2601_};
return _res;
}
else
{
uint8_t v_tag_2602_; 
lean_dec(v___y_2592_);
v_tag_2602_ = 1;
struct lean_results_1 _res = {v___y_2599_, v_tag_2602_};
return _res;
}
}
}
else
{
lean_dec(v_ref_2587_);
struct lean_results_1 _res = {v___y_2592_, v___y_2593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_realizeGlobalNameWithInfos___boxed(lean_object* v_ref_2603_, lean_object* v_id_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_res_2608_; 
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalNameWithInfos(v_ref_2603_, v_id_2604_, v_a_2605_, v_a_2606_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec(v_a_2606_);
lean_dec_ref(v_a_2605_);
return v_res_2608_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0(lean_object* v_ref_2609_, lean_object* v_as_2610_, lean_object* v_as_x27_2611_, lean_object* v_b_2612_, lean_object* v_a_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___redArg(v_ref_2609_, v_as_x27_2611_, v_b_2612_, v___y_2614_, v___y_2615_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0___boxed(lean_object* v_ref_2619_, lean_object* v_as_2620_, lean_object* v_as_x27_2621_, lean_object* v_b_2622_, lean_object* v_a_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_){
_start:
{
lean_object* v_res_2627_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_realizeGlobalNameWithInfos_spec__0(v_ref_2619_, v_as_2620_, v_as_x27_2621_, v_b_2622_, v_a_2623_, v___y_2624_, v___y_2625_);
v_res_2627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2627_, 0, _res.v0);
}
lean_dec(v___y_2625_);
lean_dec_ref(v___y_2624_);
lean_dec(v_as_x27_2621_);
lean_dec(v_as_2620_);
return v_res_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__0(lean_object* v_self_2628_){
_start:
{
lean_object* v_fst_2629_; 
v_fst_2629_ = lean_ctor_get(v_self_2628_, 0);
lean_inc(v_fst_2629_);
return v_fst_2629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__0___boxed(lean_object* v_self_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_Elab_withInfoContext_x27___redArg___lam__0(v_self_2630_);
lean_dec_ref(v_self_2630_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__1(lean_object* v_info_2632_, lean_object* v_treesSaved_2633_, lean_object* v_s_2634_){
_start:
{
if (lean_ptr_tag(v_info_2632_) == 0)
{
uint8_t v_enabled_2635_; lean_object* v_assignment_2636_; lean_object* v_lazyAssignment_2637_; lean_object* v_trees_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_2648_; 
v_enabled_2635_ = lean_ctor_get_uint8(v_s_2634_, sizeof(void*)*3);
v_assignment_2636_ = lean_ctor_get(v_s_2634_, 0);
v_lazyAssignment_2637_ = lean_ctor_get(v_s_2634_, 1);
v_trees_2638_ = lean_ctor_get(v_s_2634_, 2);
v_isSharedCheck_2648_ = !lean_is_exclusive(v_s_2634_);
if (v_isSharedCheck_2648_ == 0)
{
v___x_2640_ = v_s_2634_;
v_isShared_2641_ = v_isSharedCheck_2648_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_trees_2638_);
lean_inc(v_lazyAssignment_2637_);
lean_inc(v_assignment_2636_);
lean_dec(v_s_2634_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_2648_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v_val_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2646_; 
v_val_2642_ = lean_ctor_get(v_info_2632_, 0);
lean_inc(v_val_2642_);
lean_dec_ref_known(v_info_2632_, 1);
v___x_2643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2643_, 0, v_val_2642_);
lean_ctor_set(v___x_2643_, 1, v_trees_2638_);
v___x_2644_ = l_Lean_PersistentArray_push___redArg(v_treesSaved_2633_, v___x_2643_);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 2, v___x_2644_);
v___x_2646_ = v___x_2640_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2647_; 
v_reuseFailAlloc_2647_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2647_, 0, v_assignment_2636_);
lean_ctor_set(v_reuseFailAlloc_2647_, 1, v_lazyAssignment_2637_);
lean_ctor_set(v_reuseFailAlloc_2647_, 2, v___x_2644_);
lean_ctor_set_uint8(v_reuseFailAlloc_2647_, sizeof(void*)*3, v_enabled_2635_);
v___x_2646_ = v_reuseFailAlloc_2647_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
return v___x_2646_;
}
}
}
else
{
uint8_t v_enabled_2649_; lean_object* v_assignment_2650_; lean_object* v_lazyAssignment_2651_; lean_object* v___x_2653_; uint8_t v_isShared_2654_; uint8_t v_isSharedCheck_2667_; 
v_enabled_2649_ = lean_ctor_get_uint8(v_s_2634_, sizeof(void*)*3);
v_assignment_2650_ = lean_ctor_get(v_s_2634_, 0);
v_lazyAssignment_2651_ = lean_ctor_get(v_s_2634_, 1);
v_isSharedCheck_2667_ = !lean_is_exclusive(v_s_2634_);
if (v_isSharedCheck_2667_ == 0)
{
lean_object* v_unused_2668_; 
v_unused_2668_ = lean_ctor_get(v_s_2634_, 2);
lean_dec(v_unused_2668_);
v___x_2653_ = v_s_2634_;
v_isShared_2654_ = v_isSharedCheck_2667_;
goto v_resetjp_2652_;
}
else
{
lean_inc(v_lazyAssignment_2651_);
lean_inc(v_assignment_2650_);
lean_dec(v_s_2634_);
v___x_2653_ = lean_box(0);
v_isShared_2654_ = v_isSharedCheck_2667_;
goto v_resetjp_2652_;
}
v_resetjp_2652_:
{
lean_object* v_val_2655_; lean_object* v___x_2657_; uint8_t v_isShared_2658_; uint8_t v_isSharedCheck_2666_; 
v_val_2655_ = lean_ctor_get(v_info_2632_, 0);
v_isSharedCheck_2666_ = !lean_is_exclusive(v_info_2632_);
if (v_isSharedCheck_2666_ == 0)
{
v___x_2657_ = v_info_2632_;
v_isShared_2658_ = v_isSharedCheck_2666_;
goto v_resetjp_2656_;
}
else
{
lean_inc(v_val_2655_);
lean_dec(v_info_2632_);
v___x_2657_ = lean_box(0);
v_isShared_2658_ = v_isSharedCheck_2666_;
goto v_resetjp_2656_;
}
v_resetjp_2656_:
{
lean_object* v___x_2660_; 
if (v_isShared_2658_ == 0)
{
lean_ctor_set_tag(v___x_2657_, 2);
v___x_2660_ = v___x_2657_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_val_2655_);
v___x_2660_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2661_; lean_object* v___x_2663_; 
v___x_2661_ = l_Lean_PersistentArray_push___redArg(v_treesSaved_2633_, v___x_2660_);
if (v_isShared_2654_ == 0)
{
lean_ctor_set(v___x_2653_, 2, v___x_2661_);
v___x_2663_ = v___x_2653_;
goto v_reusejp_2662_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v_assignment_2650_);
lean_ctor_set(v_reuseFailAlloc_2664_, 1, v_lazyAssignment_2651_);
lean_ctor_set(v_reuseFailAlloc_2664_, 2, v___x_2661_);
lean_ctor_set_uint8(v_reuseFailAlloc_2664_, sizeof(void*)*3, v_enabled_2649_);
v___x_2663_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2662_;
}
v_reusejp_2662_:
{
return v___x_2663_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__2(lean_object* v_treesSaved_2669_, lean_object* v_modifyInfoState_2670_, lean_object* v_info_2671_){
_start:
{
lean_object* v___f_2672_; lean_object* v___x_2673_; 
v___f_2672_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2672_, 0, v_info_2671_);
lean_closure_set(v___f_2672_, 1, v_treesSaved_2669_);
v___x_2673_ = lean_apply_1(v_modifyInfoState_2670_, v___f_2672_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__3(lean_object* v___f_2674_, lean_object* v_info_2675_){
_start:
{
lean_object* v___x_2676_; 
v___x_2676_ = lean_apply_1(v___f_2674_, v_info_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__4(lean_object* v_toPure_2677_, lean_object* v_toBind_2678_, lean_object* v___f_2679_, lean_object* v_____do__lift_2680_){
_start:
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; 
v___x_2681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2681_, 0, v_____do__lift_2680_);
v___x_2682_ = lean_apply_2(v_toPure_2677_, lean_box(0), v___x_2681_);
v___x_2683_ = lean_apply_4(v_toBind_2678_, lean_box(0), lean_box(0), v___x_2682_, v___f_2679_);
return v___x_2683_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__6(lean_object* v_toBind_2684_, lean_object* v_mkInfoOnError_2685_, lean_object* v___f_2686_, lean_object* v_mkInfo_2687_, lean_object* v___f_2688_, lean_object* v_a_x3f_2689_){
_start:
{
if (!lean_is_scalar(v_a_x3f_2689_))
{
lean_object* v_val_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; 
lean_dec(v___f_2686_);
lean_dec(v_mkInfoOnError_2685_);
v_val_2691_ = lean_ctor_get(v_a_x3f_2689_, 0);
lean_inc(v_val_2691_);
lean_dec_ref_known(v_a_x3f_2689_, 1);
v___x_2692_ = lean_apply_1(v_mkInfo_2687_, v_val_2691_);
v___x_2693_ = lean_apply_4(v_toBind_2684_, lean_box(0), lean_box(0), v___x_2692_, v___f_2688_);
return v___x_2693_;
}
else
{
lean_object* v___x_2690_; 
lean_dec(v___f_2688_);
lean_dec(v_mkInfo_2687_);
v___x_2690_ = lean_apply_4(v_toBind_2684_, lean_box(0), lean_box(0), v_mkInfoOnError_2685_, v___f_2686_);
return v___x_2690_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__5(lean_object* v_toFunctor_2694_, lean_object* v_modifyInfoState_2695_, lean_object* v_toPure_2696_, lean_object* v_toBind_2697_, lean_object* v_mkInfoOnError_2698_, lean_object* v_mkInfo_2699_, lean_object* v_inst_2700_, lean_object* v_x_2701_, lean_object* v___f_2702_, lean_object* v_treesSaved_2703_){
_start:
{
lean_object* v_map_2704_; lean_object* v___f_2705_; lean_object* v___f_2706_; lean_object* v___f_2707_; lean_object* v___f_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; 
v_map_2704_ = lean_ctor_get(v_toFunctor_2694_, 0);
lean_inc(v_map_2704_);
lean_dec_ref(v_toFunctor_2694_);
v___f_2705_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2705_, 0, v_treesSaved_2703_);
lean_closure_set(v___f_2705_, 1, v_modifyInfoState_2695_);
v___f_2706_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2706_, 0, v___f_2705_);
lean_inc_ref(v___f_2706_);
lean_inc(v_toBind_2697_);
v___f_2707_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__4), 4, 3);
lean_closure_set(v___f_2707_, 0, v_toPure_2696_);
lean_closure_set(v___f_2707_, 1, v_toBind_2697_);
lean_closure_set(v___f_2707_, 2, v___f_2706_);
v___f_2708_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__6), 6, 5);
lean_closure_set(v___f_2708_, 0, v_toBind_2697_);
lean_closure_set(v___f_2708_, 1, v_mkInfoOnError_2698_);
lean_closure_set(v___f_2708_, 2, v___f_2707_);
lean_closure_set(v___f_2708_, 3, v_mkInfo_2699_);
lean_closure_set(v___f_2708_, 4, v___f_2706_);
v___x_2709_ = lean_apply_4(v_inst_2700_, lean_box(0), lean_box(0), v_x_2701_, v___f_2708_);
v___x_2710_ = lean_apply_4(v_map_2704_, lean_box(0), lean_box(0), v___f_2702_, v___x_2709_);
return v___x_2710_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__7(lean_object* v_x_2711_, lean_object* v_inst_2712_, lean_object* v_inst_2713_, lean_object* v_toBind_2714_, lean_object* v___f_2715_, lean_object* v_____do__lift_2716_){
_start:
{
uint8_t v_enabled_2717_; 
v_enabled_2717_ = lean_ctor_get_uint8(v_____do__lift_2716_, sizeof(void*)*3);
if (v_enabled_2717_ == 0)
{
lean_dec(v___f_2715_);
lean_dec(v_toBind_2714_);
lean_dec_ref(v_inst_2713_);
lean_dec_ref(v_inst_2712_);
lean_inc(v_x_2711_);
return v_x_2711_;
}
else
{
lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2718_ = l_Lean_Elab_getResetInfoTrees___redArg(v_inst_2712_, v_inst_2713_);
v___x_2719_ = lean_apply_4(v_toBind_2714_, lean_box(0), lean_box(0), v___x_2718_, v___f_2715_);
return v___x_2719_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed(lean_object* v_x_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_, lean_object* v_toBind_2723_, lean_object* v___f_2724_, lean_object* v_____do__lift_2725_){
_start:
{
lean_object* v_res_2726_; 
v_res_2726_ = l_Lean_Elab_withInfoContext_x27___redArg___lam__7(v_x_2720_, v_inst_2721_, v_inst_2722_, v_toBind_2723_, v___f_2724_, v_____do__lift_2725_);
lean_dec_ref(v_____do__lift_2725_);
lean_dec(v_x_2720_);
return v_res_2726_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27___redArg(lean_object* v_inst_2728_, lean_object* v_inst_2729_, lean_object* v_inst_2730_, lean_object* v_x_2731_, lean_object* v_mkInfo_2732_, lean_object* v_mkInfoOnError_2733_){
_start:
{
lean_object* v_toApplicative_2734_; lean_object* v_toBind_2735_; lean_object* v_getInfoState_2736_; lean_object* v_modifyInfoState_2737_; lean_object* v_toFunctor_2738_; lean_object* v_toPure_2739_; lean_object* v___f_2740_; lean_object* v___f_2741_; lean_object* v___f_2742_; lean_object* v___x_2743_; 
v_toApplicative_2734_ = lean_ctor_get(v_inst_2728_, 0);
v_toBind_2735_ = lean_ctor_get(v_inst_2728_, 1);
lean_inc_n(v_toBind_2735_, 3);
v_getInfoState_2736_ = lean_ctor_get(v_inst_2729_, 0);
lean_inc(v_getInfoState_2736_);
v_modifyInfoState_2737_ = lean_ctor_get(v_inst_2729_, 1);
v_toFunctor_2738_ = lean_ctor_get(v_toApplicative_2734_, 0);
v_toPure_2739_ = lean_ctor_get(v_toApplicative_2734_, 1);
v___f_2740_ = ((lean_object*)(l_Lean_Elab_withInfoContext_x27___redArg___closed__0));
lean_inc(v_x_2731_);
lean_inc(v_toPure_2739_);
lean_inc(v_modifyInfoState_2737_);
lean_inc_ref(v_toFunctor_2738_);
v___f_2741_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__5), 10, 9);
lean_closure_set(v___f_2741_, 0, v_toFunctor_2738_);
lean_closure_set(v___f_2741_, 1, v_modifyInfoState_2737_);
lean_closure_set(v___f_2741_, 2, v_toPure_2739_);
lean_closure_set(v___f_2741_, 3, v_toBind_2735_);
lean_closure_set(v___f_2741_, 4, v_mkInfoOnError_2733_);
lean_closure_set(v___f_2741_, 5, v_mkInfo_2732_);
lean_closure_set(v___f_2741_, 6, v_inst_2730_);
lean_closure_set(v___f_2741_, 7, v_x_2731_);
lean_closure_set(v___f_2741_, 8, v___f_2740_);
v___f_2742_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_2742_, 0, v_x_2731_);
lean_closure_set(v___f_2742_, 1, v_inst_2728_);
lean_closure_set(v___f_2742_, 2, v_inst_2729_);
lean_closure_set(v___f_2742_, 3, v_toBind_2735_);
lean_closure_set(v___f_2742_, 4, v___f_2741_);
v___x_2743_ = lean_apply_4(v_toBind_2735_, lean_box(0), lean_box(0), v_getInfoState_2736_, v___f_2742_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext_x27(lean_object* v_m_2744_, lean_object* v_inst_2745_, lean_object* v_inst_2746_, lean_object* v_00_u03b1_2747_, lean_object* v_inst_2748_, lean_object* v_x_2749_, lean_object* v_mkInfo_2750_, lean_object* v_mkInfoOnError_2751_){
_start:
{
lean_object* v___x_2752_; 
v___x_2752_ = l_Lean_Elab_withInfoContext_x27___redArg(v_inst_2745_, v_inst_2746_, v_inst_2748_, v_x_2749_, v_mkInfo_2750_, v_mkInfoOnError_2751_);
return v___x_2752_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__1(lean_object* v_treesSaved_2753_, lean_object* v_tree_2754_, lean_object* v_s_2755_){
_start:
{
uint8_t v_enabled_2756_; lean_object* v_assignment_2757_; lean_object* v_lazyAssignment_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2766_; 
v_enabled_2756_ = lean_ctor_get_uint8(v_s_2755_, sizeof(void*)*3);
v_assignment_2757_ = lean_ctor_get(v_s_2755_, 0);
v_lazyAssignment_2758_ = lean_ctor_get(v_s_2755_, 1);
v_isSharedCheck_2766_ = !lean_is_exclusive(v_s_2755_);
if (v_isSharedCheck_2766_ == 0)
{
lean_object* v_unused_2767_; 
v_unused_2767_ = lean_ctor_get(v_s_2755_, 2);
lean_dec(v_unused_2767_);
v___x_2760_ = v_s_2755_;
v_isShared_2761_ = v_isSharedCheck_2766_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_lazyAssignment_2758_);
lean_inc(v_assignment_2757_);
lean_dec(v_s_2755_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2766_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
lean_object* v___x_2762_; lean_object* v___x_2764_; 
v___x_2762_ = l_Lean_PersistentArray_push___redArg(v_treesSaved_2753_, v_tree_2754_);
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 2, v___x_2762_);
v___x_2764_ = v___x_2760_;
goto v_reusejp_2763_;
}
else
{
lean_object* v_reuseFailAlloc_2765_; 
v_reuseFailAlloc_2765_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2765_, 0, v_assignment_2757_);
lean_ctor_set(v_reuseFailAlloc_2765_, 1, v_lazyAssignment_2758_);
lean_ctor_set(v_reuseFailAlloc_2765_, 2, v___x_2762_);
lean_ctor_set_uint8(v_reuseFailAlloc_2765_, sizeof(void*)*3, v_enabled_2756_);
v___x_2764_ = v_reuseFailAlloc_2765_;
goto v_reusejp_2763_;
}
v_reusejp_2763_:
{
return v___x_2764_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__0(lean_object* v_treesSaved_2768_, lean_object* v_modifyInfoState_2769_, lean_object* v_tree_2770_){
_start:
{
lean_object* v___f_2771_; lean_object* v___x_2772_; 
v___f_2771_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2771_, 0, v_treesSaved_2768_);
lean_closure_set(v___f_2771_, 1, v_tree_2770_);
v___x_2772_ = lean_apply_1(v_modifyInfoState_2769_, v___f_2771_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__2(lean_object* v_mkInfoTree_2773_, lean_object* v_toBind_2774_, lean_object* v___f_2775_, lean_object* v_st_2776_){
_start:
{
lean_object* v_trees_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; 
v_trees_2777_ = lean_ctor_get(v_st_2776_, 2);
lean_inc_ref(v_trees_2777_);
lean_dec_ref(v_st_2776_);
v___x_2778_ = lean_apply_1(v_mkInfoTree_2773_, v_trees_2777_);
v___x_2779_ = lean_apply_4(v_toBind_2774_, lean_box(0), lean_box(0), v___x_2778_, v___f_2775_);
return v___x_2779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__3(lean_object* v_toBind_2780_, lean_object* v_getInfoState_2781_, lean_object* v___f_2782_, lean_object* v_x_2783_){
_start:
{
lean_object* v___x_2784_; 
v___x_2784_ = lean_apply_4(v_toBind_2780_, lean_box(0), lean_box(0), v_getInfoState_2781_, v___f_2782_);
return v___x_2784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__3___boxed(lean_object* v_toBind_2785_, lean_object* v_getInfoState_2786_, lean_object* v___f_2787_, lean_object* v_x_2788_){
_start:
{
lean_object* v_res_2789_; 
v_res_2789_ = l_Lean_Elab_withInfoTreeContext___redArg___lam__3(v_toBind_2785_, v_getInfoState_2786_, v___f_2787_, v_x_2788_);
lean_dec(v_x_2788_);
return v_res_2789_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg___lam__4(lean_object* v_toFunctor_2790_, lean_object* v_modifyInfoState_2791_, lean_object* v_mkInfoTree_2792_, lean_object* v_toBind_2793_, lean_object* v_getInfoState_2794_, lean_object* v_inst_2795_, lean_object* v_x_2796_, lean_object* v___f_2797_, lean_object* v_treesSaved_2798_){
_start:
{
lean_object* v_map_2799_; lean_object* v___f_2800_; lean_object* v___f_2801_; lean_object* v___f_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; 
v_map_2799_ = lean_ctor_get(v_toFunctor_2790_, 0);
lean_inc(v_map_2799_);
lean_dec_ref(v_toFunctor_2790_);
v___f_2800_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2800_, 0, v_treesSaved_2798_);
lean_closure_set(v___f_2800_, 1, v_modifyInfoState_2791_);
lean_inc(v_toBind_2793_);
v___f_2801_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2801_, 0, v_mkInfoTree_2792_);
lean_closure_set(v___f_2801_, 1, v_toBind_2793_);
lean_closure_set(v___f_2801_, 2, v___f_2800_);
v___f_2802_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_2802_, 0, v_toBind_2793_);
lean_closure_set(v___f_2802_, 1, v_getInfoState_2794_);
lean_closure_set(v___f_2802_, 2, v___f_2801_);
v___x_2803_ = lean_apply_4(v_inst_2795_, lean_box(0), lean_box(0), v_x_2796_, v___f_2802_);
v___x_2804_ = lean_apply_4(v_map_2799_, lean_box(0), lean_box(0), v___f_2797_, v___x_2803_);
return v___x_2804_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext___redArg(lean_object* v_inst_2805_, lean_object* v_inst_2806_, lean_object* v_inst_2807_, lean_object* v_x_2808_, lean_object* v_mkInfoTree_2809_){
_start:
{
lean_object* v_toApplicative_2810_; lean_object* v_toBind_2811_; lean_object* v_getInfoState_2812_; lean_object* v_modifyInfoState_2813_; lean_object* v_toFunctor_2814_; lean_object* v___f_2815_; lean_object* v___f_2816_; lean_object* v___f_2817_; lean_object* v___x_2818_; 
v_toApplicative_2810_ = lean_ctor_get(v_inst_2805_, 0);
v_toBind_2811_ = lean_ctor_get(v_inst_2805_, 1);
lean_inc_n(v_toBind_2811_, 3);
v_getInfoState_2812_ = lean_ctor_get(v_inst_2806_, 0);
lean_inc_n(v_getInfoState_2812_, 2);
v_modifyInfoState_2813_ = lean_ctor_get(v_inst_2806_, 1);
v_toFunctor_2814_ = lean_ctor_get(v_toApplicative_2810_, 0);
v___f_2815_ = ((lean_object*)(l_Lean_Elab_withInfoContext_x27___redArg___closed__0));
lean_inc(v_x_2808_);
lean_inc(v_modifyInfoState_2813_);
lean_inc_ref(v_toFunctor_2814_);
v___f_2816_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__4), 9, 8);
lean_closure_set(v___f_2816_, 0, v_toFunctor_2814_);
lean_closure_set(v___f_2816_, 1, v_modifyInfoState_2813_);
lean_closure_set(v___f_2816_, 2, v_mkInfoTree_2809_);
lean_closure_set(v___f_2816_, 3, v_toBind_2811_);
lean_closure_set(v___f_2816_, 4, v_getInfoState_2812_);
lean_closure_set(v___f_2816_, 5, v_inst_2807_);
lean_closure_set(v___f_2816_, 6, v_x_2808_);
lean_closure_set(v___f_2816_, 7, v___f_2815_);
v___f_2817_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_2817_, 0, v_x_2808_);
lean_closure_set(v___f_2817_, 1, v_inst_2805_);
lean_closure_set(v___f_2817_, 2, v_inst_2806_);
lean_closure_set(v___f_2817_, 3, v_toBind_2811_);
lean_closure_set(v___f_2817_, 4, v___f_2816_);
v___x_2818_ = lean_apply_4(v_toBind_2811_, lean_box(0), lean_box(0), v_getInfoState_2812_, v___f_2817_);
return v___x_2818_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoTreeContext(lean_object* v_m_2819_, lean_object* v_inst_2820_, lean_object* v_inst_2821_, lean_object* v_00_u03b1_2822_, lean_object* v_inst_2823_, lean_object* v_x_2824_, lean_object* v_mkInfoTree_2825_){
_start:
{
lean_object* v___x_2826_; 
v___x_2826_ = l_Lean_Elab_withInfoTreeContext___redArg(v_inst_2820_, v_inst_2821_, v_inst_2823_, v_x_2824_, v_mkInfoTree_2825_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg___lam__0(lean_object* v_trees_2827_, lean_object* v_toPure_2828_, lean_object* v_____do__lift_2829_){
_start:
{
lean_object* v___x_2830_; lean_object* v___x_2831_; 
v___x_2830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2830_, 0, v_____do__lift_2829_);
lean_ctor_set(v___x_2830_, 1, v_trees_2827_);
v___x_2831_ = lean_apply_2(v_toPure_2828_, lean_box(0), v___x_2830_);
return v___x_2831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg___lam__1(lean_object* v_toPure_2832_, lean_object* v_toBind_2833_, lean_object* v_mkInfo_2834_, lean_object* v_trees_2835_){
_start:
{
lean_object* v___f_2836_; lean_object* v___x_2837_; 
v___f_2836_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2836_, 0, v_trees_2835_);
lean_closure_set(v___f_2836_, 1, v_toPure_2832_);
v___x_2837_ = lean_apply_4(v_toBind_2833_, lean_box(0), lean_box(0), v_mkInfo_2834_, v___f_2836_);
return v___x_2837_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext___redArg(lean_object* v_inst_2838_, lean_object* v_inst_2839_, lean_object* v_inst_2840_, lean_object* v_x_2841_, lean_object* v_mkInfo_2842_){
_start:
{
lean_object* v_toApplicative_2843_; lean_object* v_toBind_2844_; lean_object* v_toPure_2845_; lean_object* v___f_2846_; lean_object* v___x_2847_; 
v_toApplicative_2843_ = lean_ctor_get(v_inst_2838_, 0);
v_toBind_2844_ = lean_ctor_get(v_inst_2838_, 1);
v_toPure_2845_ = lean_ctor_get(v_toApplicative_2843_, 1);
lean_inc(v_toBind_2844_);
lean_inc(v_toPure_2845_);
v___f_2846_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2846_, 0, v_toPure_2845_);
lean_closure_set(v___f_2846_, 1, v_toBind_2844_);
lean_closure_set(v___f_2846_, 2, v_mkInfo_2842_);
v___x_2847_ = l_Lean_Elab_withInfoTreeContext___redArg(v_inst_2838_, v_inst_2839_, v_inst_2840_, v_x_2841_, v___f_2846_);
return v___x_2847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoContext(lean_object* v_m_2848_, lean_object* v_inst_2849_, lean_object* v_inst_2850_, lean_object* v_00_u03b1_2851_, lean_object* v_inst_2852_, lean_object* v_x_2853_, lean_object* v_mkInfo_2854_){
_start:
{
lean_object* v_toApplicative_2855_; lean_object* v_toBind_2856_; lean_object* v_toPure_2857_; lean_object* v___f_2858_; lean_object* v___x_2859_; 
v_toApplicative_2855_ = lean_ctor_get(v_inst_2849_, 0);
v_toBind_2856_ = lean_ctor_get(v_inst_2849_, 1);
v_toPure_2857_ = lean_ctor_get(v_toApplicative_2855_, 1);
lean_inc(v_toBind_2856_);
lean_inc(v_toPure_2857_);
v___f_2858_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2858_, 0, v_toPure_2857_);
lean_closure_set(v___f_2858_, 1, v_toBind_2856_);
lean_closure_set(v___f_2858_, 2, v_mkInfo_2854_);
v___x_2859_ = l_Lean_Elab_withInfoTreeContext___redArg(v_inst_2849_, v_inst_2850_, v_inst_2852_, v_x_2853_, v___f_2858_);
return v___x_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1(lean_object* v_treesSaved_2860_, lean_object* v_trees_2861_, lean_object* v_s_2862_){
_start:
{
uint8_t v_enabled_2863_; lean_object* v_assignment_2864_; lean_object* v_lazyAssignment_2865_; lean_object* v___x_2867_; uint8_t v_isShared_2868_; uint8_t v_isSharedCheck_2873_; 
v_enabled_2863_ = lean_ctor_get_uint8(v_s_2862_, sizeof(void*)*3);
v_assignment_2864_ = lean_ctor_get(v_s_2862_, 0);
v_lazyAssignment_2865_ = lean_ctor_get(v_s_2862_, 1);
v_isSharedCheck_2873_ = !lean_is_exclusive(v_s_2862_);
if (v_isSharedCheck_2873_ == 0)
{
lean_object* v_unused_2874_; 
v_unused_2874_ = lean_ctor_get(v_s_2862_, 2);
lean_dec(v_unused_2874_);
v___x_2867_ = v_s_2862_;
v_isShared_2868_ = v_isSharedCheck_2873_;
goto v_resetjp_2866_;
}
else
{
lean_inc(v_lazyAssignment_2865_);
lean_inc(v_assignment_2864_);
lean_dec(v_s_2862_);
v___x_2867_ = lean_box(0);
v_isShared_2868_ = v_isSharedCheck_2873_;
goto v_resetjp_2866_;
}
v_resetjp_2866_:
{
lean_object* v___x_2869_; lean_object* v___x_2871_; 
v___x_2869_ = l_Lean_PersistentArray_append___redArg(v_treesSaved_2860_, v_trees_2861_);
if (v_isShared_2868_ == 0)
{
lean_ctor_set(v___x_2867_, 2, v___x_2869_);
v___x_2871_ = v___x_2867_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2872_; 
v_reuseFailAlloc_2872_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2872_, 0, v_assignment_2864_);
lean_ctor_set(v_reuseFailAlloc_2872_, 1, v_lazyAssignment_2865_);
lean_ctor_set(v_reuseFailAlloc_2872_, 2, v___x_2869_);
lean_ctor_set_uint8(v_reuseFailAlloc_2872_, sizeof(void*)*3, v_enabled_2863_);
v___x_2871_ = v_reuseFailAlloc_2872_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
return v___x_2871_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1___boxed(lean_object* v_treesSaved_2875_, lean_object* v_trees_2876_, lean_object* v_s_2877_){
_start:
{
lean_object* v_res_2878_; 
v_res_2878_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1(v_treesSaved_2875_, v_trees_2876_, v_s_2877_);
lean_dec_ref(v_trees_2876_);
return v_res_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__0(lean_object* v_treesSaved_2879_, lean_object* v_modifyInfoState_2880_, lean_object* v_trees_2881_){
_start:
{
lean_object* v___f_2882_; lean_object* v___x_2883_; 
v___f_2882_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_2882_, 0, v_treesSaved_2879_);
lean_closure_set(v___f_2882_, 1, v_trees_2881_);
v___x_2883_ = lean_apply_1(v_modifyInfoState_2880_, v___f_2882_);
return v___x_2883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2(lean_object* v_toPure_2884_, lean_object* v_tree_2885_, lean_object* v_____do__lift_2886_){
_start:
{
if (!lean_is_scalar(v_____do__lift_2886_))
{
lean_object* v_val_2888_; lean_object* v___x_2889_; lean_object* v___x_2890_; 
v_val_2888_ = lean_ctor_get(v_____do__lift_2886_, 0);
lean_inc(v_val_2888_);
v___x_2889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2889_, 0, v_val_2888_);
lean_ctor_set(v___x_2889_, 1, v_tree_2885_);
v___x_2890_ = lean_apply_2(v_toPure_2884_, lean_box(0), v___x_2889_);
return v___x_2890_;
}
else
{
lean_object* v___x_2887_; 
v___x_2887_ = lean_apply_2(v_toPure_2884_, lean_box(0), v_tree_2885_);
return v___x_2887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2___boxed(lean_object* v_toPure_2891_, lean_object* v_tree_2892_, lean_object* v_____do__lift_2893_){
_start:
{
lean_object* v_res_2894_; 
v_res_2894_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2(v_toPure_2891_, v_tree_2892_, v_____do__lift_2893_);
lean_dec(v_____do__lift_2893_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3(lean_object* v_assignment_2895_, lean_object* v_toPure_2896_, lean_object* v_toBind_2897_, lean_object* v_ctx_x3f_2898_, lean_object* v_tree_2899_){
_start:
{
lean_object* v_tree_2900_; lean_object* v___f_2901_; lean_object* v___x_2902_; 
v_tree_2900_ = l_Lean_Elab_InfoTree_substitute(v_tree_2899_, v_assignment_2895_);
v___f_2901_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_2901_, 0, v_toPure_2896_);
lean_closure_set(v___f_2901_, 1, v_tree_2900_);
v___x_2902_ = lean_apply_4(v_toBind_2897_, lean_box(0), lean_box(0), v_ctx_x3f_2898_, v___f_2901_);
return v___x_2902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3___boxed(lean_object* v_assignment_2903_, lean_object* v_toPure_2904_, lean_object* v_toBind_2905_, lean_object* v_ctx_x3f_2906_, lean_object* v_tree_2907_){
_start:
{
lean_object* v_res_2908_; 
v_res_2908_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3(v_assignment_2903_, v_toPure_2904_, v_toBind_2905_, v_ctx_x3f_2906_, v_tree_2907_);
lean_dec_ref(v_assignment_2903_);
return v_res_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__4(lean_object* v_toPure_2909_, lean_object* v_toBind_2910_, lean_object* v_ctx_x3f_2911_, lean_object* v_inst_2912_, lean_object* v___f_2913_, lean_object* v_st_2914_){
_start:
{
lean_object* v_assignment_2915_; lean_object* v_trees_2916_; lean_object* v___f_2917_; lean_object* v___x_2918_; lean_object* v___x_2919_; 
v_assignment_2915_ = lean_ctor_get(v_st_2914_, 0);
lean_inc_ref(v_assignment_2915_);
v_trees_2916_ = lean_ctor_get(v_st_2914_, 2);
lean_inc_ref(v_trees_2916_);
lean_dec_ref(v_st_2914_);
lean_inc(v_toBind_2910_);
v___f_2917_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__3___boxed), 5, 4);
lean_closure_set(v___f_2917_, 0, v_assignment_2915_);
lean_closure_set(v___f_2917_, 1, v_toPure_2909_);
lean_closure_set(v___f_2917_, 2, v_toBind_2910_);
lean_closure_set(v___f_2917_, 3, v_ctx_x3f_2911_);
v___x_2918_ = l_Lean_PersistentArray_mapM___redArg(v_inst_2912_, v___f_2917_, v_trees_2916_);
v___x_2919_ = lean_apply_4(v_toBind_2910_, lean_box(0), lean_box(0), v___x_2918_, v___f_2913_);
return v___x_2919_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__6(lean_object* v_toFunctor_2920_, lean_object* v_modifyInfoState_2921_, lean_object* v_toPure_2922_, lean_object* v_toBind_2923_, lean_object* v_ctx_x3f_2924_, lean_object* v_inst_2925_, lean_object* v_getInfoState_2926_, lean_object* v_inst_2927_, lean_object* v_x_2928_, lean_object* v___f_2929_, lean_object* v_treesSaved_2930_){
_start:
{
lean_object* v_map_2931_; lean_object* v___f_2932_; lean_object* v___f_2933_; lean_object* v___f_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; 
v_map_2931_ = lean_ctor_get(v_toFunctor_2920_, 0);
lean_inc(v_map_2931_);
lean_dec_ref(v_toFunctor_2920_);
v___f_2932_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2932_, 0, v_treesSaved_2930_);
lean_closure_set(v___f_2932_, 1, v_modifyInfoState_2921_);
lean_inc(v_toBind_2923_);
v___f_2933_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__4), 6, 5);
lean_closure_set(v___f_2933_, 0, v_toPure_2922_);
lean_closure_set(v___f_2933_, 1, v_toBind_2923_);
lean_closure_set(v___f_2933_, 2, v_ctx_x3f_2924_);
lean_closure_set(v___f_2933_, 3, v_inst_2925_);
lean_closure_set(v___f_2933_, 4, v___f_2932_);
v___f_2934_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoTreeContext___redArg___lam__3___boxed), 4, 3);
lean_closure_set(v___f_2934_, 0, v_toBind_2923_);
lean_closure_set(v___f_2934_, 1, v_getInfoState_2926_);
lean_closure_set(v___f_2934_, 2, v___f_2933_);
v___x_2935_ = lean_apply_4(v_inst_2927_, lean_box(0), lean_box(0), v_x_2928_, v___f_2934_);
v___x_2936_ = lean_apply_4(v_map_2931_, lean_box(0), lean_box(0), v___f_2929_, v___x_2935_);
return v___x_2936_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(lean_object* v_inst_2937_, lean_object* v_inst_2938_, lean_object* v_inst_2939_, lean_object* v_x_2940_, lean_object* v_ctx_x3f_2941_){
_start:
{
lean_object* v_toApplicative_2942_; lean_object* v_toBind_2943_; lean_object* v_getInfoState_2944_; lean_object* v_modifyInfoState_2945_; lean_object* v_toFunctor_2946_; lean_object* v_toPure_2947_; lean_object* v___f_2948_; lean_object* v___f_2949_; lean_object* v___f_2950_; lean_object* v___x_2951_; 
v_toApplicative_2942_ = lean_ctor_get(v_inst_2937_, 0);
v_toBind_2943_ = lean_ctor_get(v_inst_2937_, 1);
lean_inc_n(v_toBind_2943_, 3);
v_getInfoState_2944_ = lean_ctor_get(v_inst_2938_, 0);
lean_inc_n(v_getInfoState_2944_, 2);
v_modifyInfoState_2945_ = lean_ctor_get(v_inst_2938_, 1);
v_toFunctor_2946_ = lean_ctor_get(v_toApplicative_2942_, 0);
v_toPure_2947_ = lean_ctor_get(v_toApplicative_2942_, 1);
v___f_2948_ = ((lean_object*)(l_Lean_Elab_withInfoContext_x27___redArg___closed__0));
lean_inc(v_x_2940_);
lean_inc_ref(v_inst_2937_);
lean_inc(v_toPure_2947_);
lean_inc(v_modifyInfoState_2945_);
lean_inc_ref(v_toFunctor_2946_);
v___f_2949_ = lean_alloc_closure((void*)(l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg___lam__6), 11, 10);
lean_closure_set(v___f_2949_, 0, v_toFunctor_2946_);
lean_closure_set(v___f_2949_, 1, v_modifyInfoState_2945_);
lean_closure_set(v___f_2949_, 2, v_toPure_2947_);
lean_closure_set(v___f_2949_, 3, v_toBind_2943_);
lean_closure_set(v___f_2949_, 4, v_ctx_x3f_2941_);
lean_closure_set(v___f_2949_, 5, v_inst_2937_);
lean_closure_set(v___f_2949_, 6, v_getInfoState_2944_);
lean_closure_set(v___f_2949_, 7, v_inst_2939_);
lean_closure_set(v___f_2949_, 8, v_x_2940_);
lean_closure_set(v___f_2949_, 9, v___f_2948_);
v___f_2950_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_2950_, 0, v_x_2940_);
lean_closure_set(v___f_2950_, 1, v_inst_2937_);
lean_closure_set(v___f_2950_, 2, v_inst_2938_);
lean_closure_set(v___f_2950_, 3, v_toBind_2943_);
lean_closure_set(v___f_2950_, 4, v___f_2949_);
v___x_2951_ = lean_apply_4(v_toBind_2943_, lean_box(0), lean_box(0), v_getInfoState_2944_, v___f_2950_);
return v___x_2951_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext(lean_object* v_m_2952_, lean_object* v_inst_2953_, lean_object* v_inst_2954_, lean_object* v_00_u03b1_2955_, lean_object* v_inst_2956_, lean_object* v_x_2957_, lean_object* v_ctx_x3f_2958_){
_start:
{
lean_object* v___x_2959_; 
v___x_2959_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(v_inst_2953_, v_inst_2954_, v_inst_2956_, v_x_2957_, v_ctx_x3f_2958_);
return v___x_2959_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___redArg___lam__0(lean_object* v_toPure_2960_, lean_object* v_____do__lift_2961_){
_start:
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; 
v___x_2962_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2962_, 0, v_____do__lift_2961_);
v___x_2963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2963_, 0, v___x_2962_);
v___x_2964_ = lean_apply_2(v_toPure_2960_, lean_box(0), v___x_2963_);
return v___x_2964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext___redArg(lean_object* v_inst_2965_, lean_object* v_inst_2966_, lean_object* v_inst_2967_, lean_object* v_inst_2968_, lean_object* v_inst_2969_, lean_object* v_inst_2970_, lean_object* v_inst_2971_, lean_object* v_inst_2972_, lean_object* v_inst_2973_, lean_object* v_x_2974_){
_start:
{
lean_object* v_toApplicative_2975_; lean_object* v_toBind_2976_; lean_object* v_toPure_2977_; lean_object* v___x_2978_; lean_object* v___f_2979_; lean_object* v___x_2980_; lean_object* v___x_2981_; 
v_toApplicative_2975_ = lean_ctor_get(v_inst_2965_, 0);
v_toBind_2976_ = lean_ctor_get(v_inst_2965_, 1);
v_toPure_2977_ = lean_ctor_get(v_toApplicative_2975_, 1);
lean_inc_ref(v_inst_2965_);
v___x_2978_ = l_Lean_Elab_CommandContextInfo_save___redArg(v_inst_2965_, v_inst_2969_, v_inst_2971_, v_inst_2970_, v_inst_2972_, v_inst_2967_, v_inst_2973_);
lean_inc(v_toPure_2977_);
v___f_2979_ = lean_alloc_closure((void*)(l_Lean_Elab_withSaveInfoContext___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2979_, 0, v_toPure_2977_);
lean_inc(v_toBind_2976_);
v___x_2980_ = lean_apply_4(v_toBind_2976_, lean_box(0), lean_box(0), v___x_2978_, v___f_2979_);
v___x_2981_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(v_inst_2965_, v_inst_2966_, v_inst_2968_, v_x_2974_, v___x_2980_);
return v___x_2981_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveInfoContext(lean_object* v_m_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_00_u03b1_2985_, lean_object* v_inst_2986_, lean_object* v_inst_2987_, lean_object* v_inst_2988_, lean_object* v_inst_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_x_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = l_Lean_Elab_withSaveInfoContext___redArg(v_inst_2983_, v_inst_2984_, v_inst_2986_, v_inst_2987_, v_inst_2988_, v_inst_2989_, v_inst_2990_, v_inst_2991_, v_inst_2992_, v_x_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext___redArg___lam__0(lean_object* v_toPure_2995_, lean_object* v_____x_2996_){
_start:
{
if (lean_obj_tag(v_____x_2996_) == 1)
{
lean_object* v_val_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3006_; 
v_val_2997_ = lean_ctor_get(v_____x_2996_, 0);
v_isSharedCheck_3006_ = !lean_is_exclusive(v_____x_2996_);
if (v_isSharedCheck_3006_ == 0)
{
v___x_2999_ = v_____x_2996_;
v_isShared_3000_ = v_isSharedCheck_3006_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_val_2997_);
lean_dec(v_____x_2996_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3006_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v___x_3001_; lean_object* v___x_3003_; 
v___x_3001_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3001_, 0, v_val_2997_);
if (v_isShared_3000_ == 0)
{
lean_ctor_set(v___x_2999_, 0, v___x_3001_);
v___x_3003_ = v___x_2999_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3005_; 
v_reuseFailAlloc_3005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3005_, 0, v___x_3001_);
v___x_3003_ = v_reuseFailAlloc_3005_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
lean_object* v___x_3004_; 
v___x_3004_ = lean_apply_2(v_toPure_2995_, lean_box(0), v___x_3003_);
return v___x_3004_;
}
}
}
else
{
lean_object* v___x_3007_; lean_object* v___x_3008_; 
lean_dec(v_____x_2996_);
v___x_3007_ = lean_box(0);
v___x_3008_ = lean_apply_2(v_toPure_2995_, lean_box(0), v___x_3007_);
return v___x_3008_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext___redArg(lean_object* v_inst_3009_, lean_object* v_inst_3010_, lean_object* v_inst_3011_, lean_object* v_inst_3012_, lean_object* v_x_3013_){
_start:
{
lean_object* v_toApplicative_3014_; lean_object* v_toBind_3015_; lean_object* v_toPure_3016_; lean_object* v___f_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; 
v_toApplicative_3014_ = lean_ctor_get(v_inst_3009_, 0);
v_toBind_3015_ = lean_ctor_get(v_inst_3009_, 1);
v_toPure_3016_ = lean_ctor_get(v_toApplicative_3014_, 1);
lean_inc(v_toPure_3016_);
v___f_3017_ = lean_alloc_closure((void*)(l_Lean_Elab_withSaveParentDeclInfoContext___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3017_, 0, v_toPure_3016_);
lean_inc(v_toBind_3015_);
v___x_3018_ = lean_apply_4(v_toBind_3015_, lean_box(0), lean_box(0), v_inst_3012_, v___f_3017_);
v___x_3019_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(v_inst_3009_, v_inst_3010_, v_inst_3011_, v_x_3013_, v___x_3018_);
return v___x_3019_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveParentDeclInfoContext(lean_object* v_m_3020_, lean_object* v_inst_3021_, lean_object* v_inst_3022_, lean_object* v_00_u03b1_3023_, lean_object* v_inst_3024_, lean_object* v_inst_3025_, lean_object* v_x_3026_){
_start:
{
lean_object* v___x_3027_; 
v___x_3027_ = l_Lean_Elab_withSaveParentDeclInfoContext___redArg(v_inst_3021_, v_inst_3022_, v_inst_3024_, v_inst_3025_, v_x_3026_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg___lam__0(lean_object* v_toPure_3028_, lean_object* v_autoImplicits_3029_){
_start:
{
lean_object* v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3030_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3030_, 0, v_autoImplicits_3029_);
v___x_3031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3031_, 0, v___x_3030_);
v___x_3032_ = lean_apply_2(v_toPure_3028_, lean_box(0), v___x_3031_);
return v___x_3032_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg(lean_object* v_inst_3033_, lean_object* v_inst_3034_, lean_object* v_inst_3035_, lean_object* v_inst_3036_, lean_object* v_x_3037_){
_start:
{
lean_object* v_toApplicative_3038_; lean_object* v_toBind_3039_; lean_object* v_toPure_3040_; lean_object* v___f_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v_toApplicative_3038_ = lean_ctor_get(v_inst_3033_, 0);
v_toBind_3039_ = lean_ctor_get(v_inst_3033_, 1);
v_toPure_3040_ = lean_ctor_get(v_toApplicative_3038_, 1);
lean_inc(v_toPure_3040_);
v___f_3041_ = lean_alloc_closure((void*)(l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3041_, 0, v_toPure_3040_);
lean_inc(v_toBind_3039_);
v___x_3042_ = lean_apply_4(v_toBind_3039_, lean_box(0), lean_box(0), v_inst_3036_, v___f_3041_);
v___x_3043_ = l___private_Lean_Elab_InfoTree_Main_0__Lean_Elab_withSavedPartialInfoContext___redArg(v_inst_3033_, v_inst_3034_, v_inst_3035_, v_x_3037_, v___x_3042_);
return v___x_3043_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withSaveAutoImplicitInfoContext(lean_object* v_m_3044_, lean_object* v_inst_3045_, lean_object* v_inst_3046_, lean_object* v_00_u03b1_3047_, lean_object* v_inst_3048_, lean_object* v_inst_3049_, lean_object* v_x_3050_){
_start:
{
lean_object* v___x_3051_; 
v___x_3051_ = l_Lean_Elab_withSaveAutoImplicitInfoContext___redArg(v_inst_3045_, v_inst_3046_, v_inst_3048_, v_inst_3049_, v_x_3050_);
return v___x_3051_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0(lean_object* v___x_3052_, lean_object* v___x_3053_, lean_object* v_mvarId_3054_, lean_object* v_toPure_3055_, lean_object* v_____do__lift_3056_){
_start:
{
lean_object* v_assignment_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; 
v_assignment_3057_ = lean_ctor_get(v_____do__lift_3056_, 0);
v___x_3058_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___x_3052_, v___x_3053_, v_assignment_3057_, v_mvarId_3054_);
v___x_3059_ = lean_apply_2(v_toPure_3055_, lean_box(0), v___x_3058_);
return v___x_3059_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0___boxed(lean_object* v___x_3060_, lean_object* v___x_3061_, lean_object* v_mvarId_3062_, lean_object* v_toPure_3063_, lean_object* v_____do__lift_3064_){
_start:
{
lean_object* v_res_3065_; 
v_res_3065_ = l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0(v___x_3060_, v___x_3061_, v_mvarId_3062_, v_toPure_3063_, v_____do__lift_3064_);
lean_dec_ref(v_____do__lift_3064_);
return v_res_3065_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg(lean_object* v_inst_3068_, lean_object* v_inst_3069_, lean_object* v_mvarId_3070_){
_start:
{
lean_object* v_toApplicative_3071_; lean_object* v_toBind_3072_; lean_object* v_getInfoState_3073_; lean_object* v_toPure_3074_; lean_object* v___x_3075_; lean_object* v___x_3076_; lean_object* v___f_3077_; lean_object* v___x_3078_; 
v_toApplicative_3071_ = lean_ctor_get(v_inst_3068_, 0);
lean_inc_ref(v_toApplicative_3071_);
v_toBind_3072_ = lean_ctor_get(v_inst_3068_, 1);
lean_inc(v_toBind_3072_);
lean_dec_ref(v_inst_3068_);
v_getInfoState_3073_ = lean_ctor_get(v_inst_3069_, 0);
lean_inc(v_getInfoState_3073_);
lean_dec_ref(v_inst_3069_);
v_toPure_3074_ = lean_ctor_get(v_toApplicative_3071_, 1);
lean_inc(v_toPure_3074_);
lean_dec_ref(v_toApplicative_3071_);
v___x_3075_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0));
v___x_3076_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1));
v___f_3077_ = lean_alloc_closure((void*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3077_, 0, v___x_3075_);
lean_closure_set(v___f_3077_, 1, v___x_3076_);
lean_closure_set(v___f_3077_, 2, v_mvarId_3070_);
lean_closure_set(v___f_3077_, 3, v_toPure_3074_);
v___x_3078_ = lean_apply_4(v_toBind_3072_, lean_box(0), lean_box(0), v_getInfoState_3073_, v___f_3077_);
return v___x_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoHoleIdAssignment_x3f(lean_object* v_m_3079_, lean_object* v_inst_3080_, lean_object* v_inst_3081_, lean_object* v_mvarId_3082_){
_start:
{
lean_object* v___x_3083_; 
v___x_3083_ = l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg(v_inst_3080_, v_inst_3081_, v_mvarId_3082_);
return v___x_3083_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__0(lean_object* v___x_3084_, lean_object* v___x_3085_, lean_object* v_mvarId_3086_, lean_object* v_infoTree_3087_, lean_object* v_s_3088_){
_start:
{
uint8_t v_enabled_3089_; lean_object* v_assignment_3090_; lean_object* v_lazyAssignment_3091_; lean_object* v_trees_3092_; lean_object* v___x_3094_; uint8_t v_isShared_3095_; uint8_t v_isSharedCheck_3100_; 
v_enabled_3089_ = lean_ctor_get_uint8(v_s_3088_, sizeof(void*)*3);
v_assignment_3090_ = lean_ctor_get(v_s_3088_, 0);
v_lazyAssignment_3091_ = lean_ctor_get(v_s_3088_, 1);
v_trees_3092_ = lean_ctor_get(v_s_3088_, 2);
v_isSharedCheck_3100_ = !lean_is_exclusive(v_s_3088_);
if (v_isSharedCheck_3100_ == 0)
{
v___x_3094_ = v_s_3088_;
v_isShared_3095_ = v_isSharedCheck_3100_;
goto v_resetjp_3093_;
}
else
{
lean_inc(v_trees_3092_);
lean_inc(v_lazyAssignment_3091_);
lean_inc(v_assignment_3090_);
lean_dec(v_s_3088_);
v___x_3094_ = lean_box(0);
v_isShared_3095_ = v_isSharedCheck_3100_;
goto v_resetjp_3093_;
}
v_resetjp_3093_:
{
lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3096_ = l_Lean_PersistentHashMap_insert___redArg(v___x_3084_, v___x_3085_, v_assignment_3090_, v_mvarId_3086_, v_infoTree_3087_);
if (v_isShared_3095_ == 0)
{
lean_ctor_set(v___x_3094_, 0, v___x_3096_);
v___x_3098_ = v___x_3094_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3099_; 
v_reuseFailAlloc_3099_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3099_, 0, v___x_3096_);
lean_ctor_set(v_reuseFailAlloc_3099_, 1, v_lazyAssignment_3091_);
lean_ctor_set(v_reuseFailAlloc_3099_, 2, v_trees_3092_);
lean_ctor_set_uint8(v_reuseFailAlloc_3099_, sizeof(void*)*3, v_enabled_3089_);
v___x_3098_ = v_reuseFailAlloc_3099_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
return v___x_3098_;
}
}
}
}
static lean_object* _init_l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; 
v___x_3104_ = ((lean_object*)(l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__2));
v___x_3105_ = lean_unsigned_to_nat(2u);
v___x_3106_ = lean_unsigned_to_nat(384u);
v___x_3107_ = ((lean_object*)(l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__1));
v___x_3108_ = ((lean_object*)(l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__0));
v___x_3109_ = l_mkPanicMessageWithDecl(v___x_3108_, v___x_3107_, v___x_3106_, v___x_3105_, v___x_3104_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1(lean_object* v_inst_3110_, lean_object* v___f_3111_, lean_object* v___x_3112_, lean_object* v_____do__lift_3113_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3113_))
{
lean_object* v___x_3116_; lean_object* v___x_3117_; 
lean_dec_ref(v___f_3111_);
lean_dec_ref(v_inst_3110_);
v___x_3116_ = lean_obj_once(&l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3, &l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3_once, _init_l_Lean_Elab_assignInfoHoleId___redArg___lam__1___closed__3);
v___x_3117_ = l_panic___redArg(v___x_3112_, v___x_3116_);
return v___x_3117_;
}
else
{
lean_object* v_modifyInfoState_3114_; lean_object* v___x_3115_; 
v_modifyInfoState_3114_ = lean_ctor_get(v_inst_3110_, 1);
lean_inc(v_modifyInfoState_3114_);
lean_dec_ref(v_inst_3110_);
v___x_3115_ = lean_apply_1(v_modifyInfoState_3114_, v___f_3111_);
return v___x_3115_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg___lam__1___boxed(lean_object* v_inst_3118_, lean_object* v___f_3119_, lean_object* v___x_3120_, lean_object* v_____do__lift_3121_){
_start:
{
lean_object* v_res_3122_; 
v_res_3122_ = l_Lean_Elab_assignInfoHoleId___redArg___lam__1(v_inst_3118_, v___f_3119_, v___x_3120_, v_____do__lift_3121_);
lean_dec(v_____do__lift_3121_);
lean_dec(v___x_3120_);
return v_res_3122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId___redArg(lean_object* v_inst_3123_, lean_object* v_inst_3124_, lean_object* v_mvarId_3125_, lean_object* v_infoTree_3126_){
_start:
{
lean_object* v_toBind_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___f_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___f_3134_; lean_object* v___x_3135_; 
v_toBind_3127_ = lean_ctor_get(v_inst_3123_, 1);
lean_inc(v_toBind_3127_);
v___x_3128_ = lean_box(0);
v___x_3129_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0));
v___x_3130_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1));
lean_inc(v_mvarId_3125_);
v___f_3131_ = lean_alloc_closure((void*)(l_Lean_Elab_assignInfoHoleId___redArg___lam__0), 5, 4);
lean_closure_set(v___f_3131_, 0, v___x_3129_);
lean_closure_set(v___f_3131_, 1, v___x_3130_);
lean_closure_set(v___f_3131_, 2, v_mvarId_3125_);
lean_closure_set(v___f_3131_, 3, v_infoTree_3126_);
lean_inc_ref(v_inst_3124_);
lean_inc_ref(v_inst_3123_);
v___x_3132_ = l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg(v_inst_3123_, v_inst_3124_, v_mvarId_3125_);
v___x_3133_ = l_instInhabitedOfMonad___redArg(v_inst_3123_, v___x_3128_);
v___f_3134_ = lean_alloc_closure((void*)(l_Lean_Elab_assignInfoHoleId___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_3134_, 0, v_inst_3124_);
lean_closure_set(v___f_3134_, 1, v___f_3131_);
lean_closure_set(v___f_3134_, 2, v___x_3133_);
v___x_3135_ = lean_apply_4(v_toBind_3127_, lean_box(0), lean_box(0), v___x_3132_, v___f_3134_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_assignInfoHoleId(lean_object* v_m_3136_, lean_object* v_inst_3137_, lean_object* v_inst_3138_, lean_object* v_mvarId_3139_, lean_object* v_infoTree_3140_){
_start:
{
lean_object* v___x_3141_; 
v___x_3141_ = l_Lean_Elab_assignInfoHoleId___redArg(v_inst_3137_, v_inst_3138_, v_mvarId_3139_, v_infoTree_3140_);
return v___x_3141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___redArg___lam__0(lean_object* v_stx_3142_, lean_object* v_output_3143_, lean_object* v_toPure_3144_, lean_object* v_____do__lift_3145_){
_start:
{
lean_object* v___x_3146_; lean_object* v___x_3147_; lean_object* v___x_3148_; 
v___x_3146_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3146_, 0, v_____do__lift_3145_);
lean_ctor_set(v___x_3146_, 1, v_stx_3142_);
lean_ctor_set(v___x_3146_, 2, v_output_3143_);
v___x_3147_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3147_, 0, v___x_3146_);
v___x_3148_ = lean_apply_2(v_toPure_3144_, lean_box(0), v___x_3147_);
return v___x_3148_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo___redArg(lean_object* v_inst_3149_, lean_object* v_inst_3150_, lean_object* v_inst_3151_, lean_object* v_inst_3152_, lean_object* v_stx_3153_, lean_object* v_output_3154_, lean_object* v_x_3155_){
_start:
{
lean_object* v_toApplicative_3156_; lean_object* v_toBind_3157_; lean_object* v_toPure_3158_; lean_object* v___f_3159_; lean_object* v_mkInfo_3160_; lean_object* v___f_3161_; lean_object* v___x_3162_; 
v_toApplicative_3156_ = lean_ctor_get(v_inst_3150_, 0);
v_toBind_3157_ = lean_ctor_get(v_inst_3150_, 1);
v_toPure_3158_ = lean_ctor_get(v_toApplicative_3156_, 1);
lean_inc_n(v_toPure_3158_, 2);
v___f_3159_ = lean_alloc_closure((void*)(l_Lean_Elab_withMacroExpansionInfo___redArg___lam__0), 4, 3);
lean_closure_set(v___f_3159_, 0, v_stx_3153_);
lean_closure_set(v___f_3159_, 1, v_output_3154_);
lean_closure_set(v___f_3159_, 2, v_toPure_3158_);
lean_inc_n(v_toBind_3157_, 2);
v_mkInfo_3160_ = lean_apply_4(v_toBind_3157_, lean_box(0), lean_box(0), v_inst_3152_, v___f_3159_);
v___f_3161_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext___redArg___lam__1), 4, 3);
lean_closure_set(v___f_3161_, 0, v_toPure_3158_);
lean_closure_set(v___f_3161_, 1, v_toBind_3157_);
lean_closure_set(v___f_3161_, 2, v_mkInfo_3160_);
v___x_3162_ = l_Lean_Elab_withInfoTreeContext___redArg(v_inst_3150_, v_inst_3151_, v_inst_3149_, v_x_3155_, v___f_3161_);
return v___x_3162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withMacroExpansionInfo(lean_object* v_m_3163_, lean_object* v_00_u03b1_3164_, lean_object* v_inst_3165_, lean_object* v_inst_3166_, lean_object* v_inst_3167_, lean_object* v_inst_3168_, lean_object* v_stx_3169_, lean_object* v_output_3170_, lean_object* v_x_3171_){
_start:
{
lean_object* v___x_3172_; 
v___x_3172_ = l_Lean_Elab_withMacroExpansionInfo___redArg(v_inst_3165_, v_inst_3166_, v_inst_3167_, v_inst_3168_, v_stx_3169_, v_output_3170_, v_x_3171_);
return v___x_3172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__1(lean_object* v_treesSaved_3173_, lean_object* v___x_3174_, lean_object* v___x_3175_, lean_object* v___x_3176_, lean_object* v_mvarId_3177_, lean_object* v_s_3178_){
_start:
{
lean_object* v_trees_3179_; uint8_t v_enabled_3180_; lean_object* v_assignment_3181_; lean_object* v_lazyAssignment_3182_; lean_object* v___x_3184_; uint8_t v_isShared_3185_; uint8_t v_isSharedCheck_3199_; 
v_trees_3179_ = lean_ctor_get(v_s_3178_, 2);
v_enabled_3180_ = lean_ctor_get_uint8(v_s_3178_, sizeof(void*)*3);
v_assignment_3181_ = lean_ctor_get(v_s_3178_, 0);
v_lazyAssignment_3182_ = lean_ctor_get(v_s_3178_, 1);
v_isSharedCheck_3199_ = !lean_is_exclusive(v_s_3178_);
if (v_isSharedCheck_3199_ == 0)
{
v___x_3184_ = v_s_3178_;
v_isShared_3185_ = v_isSharedCheck_3199_;
goto v_resetjp_3183_;
}
else
{
lean_inc(v_trees_3179_);
lean_inc(v_lazyAssignment_3182_);
lean_inc(v_assignment_3181_);
lean_dec(v_s_3178_);
v___x_3184_ = lean_box(0);
v_isShared_3185_ = v_isSharedCheck_3199_;
goto v_resetjp_3183_;
}
v_resetjp_3183_:
{
lean_object* v_size_3186_; lean_object* v___x_3187_; uint8_t v___x_3188_; 
v_size_3186_ = lean_ctor_get(v_trees_3179_, 2);
v___x_3187_ = lean_unsigned_to_nat(0u);
v___x_3188_ = lean_nat_dec_lt(v___x_3187_, v_size_3186_);
if (v___x_3188_ == 0)
{
lean_object* v___x_3190_; 
lean_dec_ref(v_trees_3179_);
lean_dec(v_mvarId_3177_);
lean_dec_ref(v___x_3176_);
lean_dec_ref(v___x_3175_);
if (v_isShared_3185_ == 0)
{
lean_ctor_set(v___x_3184_, 2, v_treesSaved_3173_);
v___x_3190_ = v___x_3184_;
goto v_reusejp_3189_;
}
else
{
lean_object* v_reuseFailAlloc_3191_; 
v_reuseFailAlloc_3191_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3191_, 0, v_assignment_3181_);
lean_ctor_set(v_reuseFailAlloc_3191_, 1, v_lazyAssignment_3182_);
lean_ctor_set(v_reuseFailAlloc_3191_, 2, v_treesSaved_3173_);
lean_ctor_set_uint8(v_reuseFailAlloc_3191_, sizeof(void*)*3, v_enabled_3180_);
v___x_3190_ = v_reuseFailAlloc_3191_;
goto v_reusejp_3189_;
}
v_reusejp_3189_:
{
return v___x_3190_;
}
}
else
{
lean_object* v___x_3192_; lean_object* v___x_3193_; lean_object* v___x_3194_; lean_object* v___x_3195_; lean_object* v___x_3197_; 
v___x_3192_ = lean_unsigned_to_nat(1u);
v___x_3193_ = lean_nat_sub(v_size_3186_, v___x_3192_);
v___x_3194_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3174_, v_trees_3179_, v___x_3193_);
lean_dec(v___x_3193_);
lean_dec_ref(v_trees_3179_);
v___x_3195_ = l_Lean_PersistentHashMap_insert___redArg(v___x_3175_, v___x_3176_, v_assignment_3181_, v_mvarId_3177_, v___x_3194_);
if (v_isShared_3185_ == 0)
{
lean_ctor_set(v___x_3184_, 2, v_treesSaved_3173_);
lean_ctor_set(v___x_3184_, 0, v___x_3195_);
v___x_3197_ = v___x_3184_;
goto v_reusejp_3196_;
}
else
{
lean_object* v_reuseFailAlloc_3198_; 
v_reuseFailAlloc_3198_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3198_, 0, v___x_3195_);
lean_ctor_set(v_reuseFailAlloc_3198_, 1, v_lazyAssignment_3182_);
lean_ctor_set(v_reuseFailAlloc_3198_, 2, v_treesSaved_3173_);
lean_ctor_set_uint8(v_reuseFailAlloc_3198_, sizeof(void*)*3, v_enabled_3180_);
v___x_3197_ = v_reuseFailAlloc_3198_;
goto v_reusejp_3196_;
}
v_reusejp_3196_:
{
return v___x_3197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__1___boxed(lean_object* v_treesSaved_3200_, lean_object* v___x_3201_, lean_object* v___x_3202_, lean_object* v___x_3203_, lean_object* v_mvarId_3204_, lean_object* v_s_3205_){
_start:
{
lean_object* v_res_3206_; 
v_res_3206_ = l_Lean_Elab_withInfoHole___redArg___lam__1(v_treesSaved_3200_, v___x_3201_, v___x_3202_, v___x_3203_, v_mvarId_3204_, v_s_3205_);
lean_dec_ref(v___x_3201_);
return v_res_3206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__0(lean_object* v_modifyInfoState_3207_, lean_object* v___f_3208_, lean_object* v_x_3209_){
_start:
{
lean_object* v___x_3210_; 
v___x_3210_ = lean_apply_1(v_modifyInfoState_3207_, v___f_3208_);
return v___x_3210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__0___boxed(lean_object* v_modifyInfoState_3211_, lean_object* v___f_3212_, lean_object* v_x_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Lean_Elab_withInfoHole___redArg___lam__0(v_modifyInfoState_3211_, v___f_3212_, v_x_3213_);
lean_dec(v_x_3213_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg___lam__2(lean_object* v_toFunctor_3215_, lean_object* v___x_3216_, lean_object* v___x_3217_, lean_object* v___x_3218_, lean_object* v_mvarId_3219_, lean_object* v_modifyInfoState_3220_, lean_object* v_inst_3221_, lean_object* v_x_3222_, lean_object* v___f_3223_, lean_object* v_treesSaved_3224_){
_start:
{
lean_object* v_map_3225_; lean_object* v___f_3226_; lean_object* v___f_3227_; lean_object* v___x_3228_; lean_object* v___x_3229_; 
v_map_3225_ = lean_ctor_get(v_toFunctor_3215_, 0);
lean_inc(v_map_3225_);
lean_dec_ref(v_toFunctor_3215_);
v___f_3226_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoHole___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_3226_, 0, v_treesSaved_3224_);
lean_closure_set(v___f_3226_, 1, v___x_3216_);
lean_closure_set(v___f_3226_, 2, v___x_3217_);
lean_closure_set(v___f_3226_, 3, v___x_3218_);
lean_closure_set(v___f_3226_, 4, v_mvarId_3219_);
v___f_3227_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoHole___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_3227_, 0, v_modifyInfoState_3220_);
lean_closure_set(v___f_3227_, 1, v___f_3226_);
v___x_3228_ = lean_apply_4(v_inst_3221_, lean_box(0), lean_box(0), v_x_3222_, v___f_3227_);
v___x_3229_ = lean_apply_4(v_map_3225_, lean_box(0), lean_box(0), v___f_3223_, v___x_3228_);
return v___x_3229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole___redArg(lean_object* v_inst_3230_, lean_object* v_inst_3231_, lean_object* v_inst_3232_, lean_object* v_mvarId_3233_, lean_object* v_x_3234_){
_start:
{
lean_object* v_toApplicative_3235_; lean_object* v_toBind_3236_; lean_object* v_getInfoState_3237_; lean_object* v_modifyInfoState_3238_; lean_object* v_toFunctor_3239_; lean_object* v___f_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; lean_object* v___x_3243_; lean_object* v___f_3244_; lean_object* v___f_3245_; lean_object* v___x_3246_; 
v_toApplicative_3235_ = lean_ctor_get(v_inst_3231_, 0);
v_toBind_3236_ = lean_ctor_get(v_inst_3231_, 1);
lean_inc_n(v_toBind_3236_, 2);
v_getInfoState_3237_ = lean_ctor_get(v_inst_3232_, 0);
lean_inc(v_getInfoState_3237_);
v_modifyInfoState_3238_ = lean_ctor_get(v_inst_3232_, 1);
v_toFunctor_3239_ = lean_ctor_get(v_toApplicative_3235_, 0);
v___f_3240_ = ((lean_object*)(l_Lean_Elab_withInfoContext_x27___redArg___closed__0));
v___x_3241_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0));
v___x_3242_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1));
v___x_3243_ = l_Lean_Elab_instInhabitedInfoTree_default;
lean_inc(v_x_3234_);
lean_inc(v_modifyInfoState_3238_);
lean_inc_ref(v_toFunctor_3239_);
v___f_3244_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoHole___redArg___lam__2), 10, 9);
lean_closure_set(v___f_3244_, 0, v_toFunctor_3239_);
lean_closure_set(v___f_3244_, 1, v___x_3243_);
lean_closure_set(v___f_3244_, 2, v___x_3241_);
lean_closure_set(v___f_3244_, 3, v___x_3242_);
lean_closure_set(v___f_3244_, 4, v_mvarId_3233_);
lean_closure_set(v___f_3244_, 5, v_modifyInfoState_3238_);
lean_closure_set(v___f_3244_, 6, v_inst_3230_);
lean_closure_set(v___f_3244_, 7, v_x_3234_);
lean_closure_set(v___f_3244_, 8, v___f_3240_);
v___f_3245_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_3245_, 0, v_x_3234_);
lean_closure_set(v___f_3245_, 1, v_inst_3231_);
lean_closure_set(v___f_3245_, 2, v_inst_3232_);
lean_closure_set(v___f_3245_, 3, v_toBind_3236_);
lean_closure_set(v___f_3245_, 4, v___f_3244_);
v___x_3246_ = lean_apply_4(v_toBind_3236_, lean_box(0), lean_box(0), v_getInfoState_3237_, v___f_3245_);
return v___x_3246_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withInfoHole(lean_object* v_m_3247_, lean_object* v_00_u03b1_3248_, lean_object* v_inst_3249_, lean_object* v_inst_3250_, lean_object* v_inst_3251_, lean_object* v_mvarId_3252_, lean_object* v_x_3253_){
_start:
{
lean_object* v_toApplicative_3254_; lean_object* v_toBind_3255_; lean_object* v_getInfoState_3256_; lean_object* v_modifyInfoState_3257_; lean_object* v_toFunctor_3258_; lean_object* v___f_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___f_3263_; lean_object* v___f_3264_; lean_object* v___x_3265_; 
v_toApplicative_3254_ = lean_ctor_get(v_inst_3250_, 0);
v_toBind_3255_ = lean_ctor_get(v_inst_3250_, 1);
lean_inc_n(v_toBind_3255_, 2);
v_getInfoState_3256_ = lean_ctor_get(v_inst_3251_, 0);
lean_inc(v_getInfoState_3256_);
v_modifyInfoState_3257_ = lean_ctor_get(v_inst_3251_, 1);
v_toFunctor_3258_ = lean_ctor_get(v_toApplicative_3254_, 0);
v___f_3259_ = ((lean_object*)(l_Lean_Elab_withInfoContext_x27___redArg___closed__0));
v___x_3260_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__0));
v___x_3261_ = ((lean_object*)(l_Lean_Elab_getInfoHoleIdAssignment_x3f___redArg___closed__1));
v___x_3262_ = l_Lean_Elab_instInhabitedInfoTree_default;
lean_inc(v_x_3253_);
lean_inc(v_modifyInfoState_3257_);
lean_inc_ref(v_toFunctor_3258_);
v___f_3263_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoHole___redArg___lam__2), 10, 9);
lean_closure_set(v___f_3263_, 0, v_toFunctor_3258_);
lean_closure_set(v___f_3263_, 1, v___x_3262_);
lean_closure_set(v___f_3263_, 2, v___x_3260_);
lean_closure_set(v___f_3263_, 3, v___x_3261_);
lean_closure_set(v___f_3263_, 4, v_mvarId_3252_);
lean_closure_set(v___f_3263_, 5, v_modifyInfoState_3257_);
lean_closure_set(v___f_3263_, 6, v_inst_3249_);
lean_closure_set(v___f_3263_, 7, v_x_3253_);
lean_closure_set(v___f_3263_, 8, v___f_3259_);
v___f_3264_ = lean_alloc_closure((void*)(l_Lean_Elab_withInfoContext_x27___redArg___lam__7___boxed), 6, 5);
lean_closure_set(v___f_3264_, 0, v_x_3253_);
lean_closure_set(v___f_3264_, 1, v_inst_3250_);
lean_closure_set(v___f_3264_, 2, v_inst_3251_);
lean_closure_set(v___f_3264_, 3, v_toBind_3255_);
lean_closure_set(v___f_3264_, 4, v___f_3263_);
v___x_3265_ = lean_apply_4(v_toBind_3255_, lean_box(0), lean_box(0), v_getInfoState_3256_, v___f_3264_);
return v___x_3265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___lam__0(uint8_t v_flag_3266_, lean_object* v_s_3267_){
_start:
{
lean_object* v_assignment_3268_; lean_object* v_lazyAssignment_3269_; lean_object* v_trees_3270_; lean_object* v___x_3272_; uint8_t v_isShared_3273_; uint8_t v_isSharedCheck_3277_; 
v_assignment_3268_ = lean_ctor_get(v_s_3267_, 0);
v_lazyAssignment_3269_ = lean_ctor_get(v_s_3267_, 1);
v_trees_3270_ = lean_ctor_get(v_s_3267_, 2);
v_isSharedCheck_3277_ = !lean_is_exclusive(v_s_3267_);
if (v_isSharedCheck_3277_ == 0)
{
v___x_3272_ = v_s_3267_;
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
else
{
lean_inc(v_trees_3270_);
lean_inc(v_lazyAssignment_3269_);
lean_inc(v_assignment_3268_);
lean_dec(v_s_3267_);
v___x_3272_ = lean_box(0);
v_isShared_3273_ = v_isSharedCheck_3277_;
goto v_resetjp_3271_;
}
v_resetjp_3271_:
{
lean_object* v___x_3275_; 
if (v_isShared_3273_ == 0)
{
v___x_3275_ = v___x_3272_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_assignment_3268_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_lazyAssignment_3269_);
lean_ctor_set(v_reuseFailAlloc_3276_, 2, v_trees_3270_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
lean_ctor_set_uint8(v___x_3275_, sizeof(void*)*3, v_flag_3266_);
return v___x_3275_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___lam__0___boxed(lean_object* v_flag_3278_, lean_object* v_s_3279_){
_start:
{
uint8_t v_flag_boxed_3280_; lean_object* v_res_3281_; 
v_flag_boxed_3280_ = lean_unbox(v_flag_3278_);
v_res_3281_ = l_Lean_Elab_enableInfoTree___redArg___lam__0(v_flag_boxed_3280_, v_s_3279_);
return v_res_3281_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg(lean_object* v_inst_3282_, uint8_t v_flag_3283_){
_start:
{
lean_object* v_modifyInfoState_3284_; lean_object* v___x_3285_; lean_object* v___f_3286_; lean_object* v___x_3287_; 
v_modifyInfoState_3284_ = lean_ctor_get(v_inst_3282_, 1);
lean_inc(v_modifyInfoState_3284_);
lean_dec_ref(v_inst_3282_);
v___x_3285_ = lean_box(v_flag_3283_);
v___f_3286_ = lean_alloc_closure((void*)(l_Lean_Elab_enableInfoTree___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3286_, 0, v___x_3285_);
v___x_3287_ = lean_apply_1(v_modifyInfoState_3284_, v___f_3286_);
return v___x_3287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___redArg___boxed(lean_object* v_inst_3288_, lean_object* v_flag_3289_){
_start:
{
uint8_t v_flag_boxed_3290_; lean_object* v_res_3291_; 
v_flag_boxed_3290_ = lean_unbox(v_flag_3289_);
v_res_3291_ = l_Lean_Elab_enableInfoTree___redArg(v_inst_3288_, v_flag_boxed_3290_);
return v_res_3291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree(lean_object* v_m_3292_, lean_object* v_inst_3293_, uint8_t v_flag_3294_){
_start:
{
lean_object* v___x_3295_; 
v___x_3295_ = l_Lean_Elab_enableInfoTree___redArg(v_inst_3293_, v_flag_3294_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_enableInfoTree___boxed(lean_object* v_m_3296_, lean_object* v_inst_3297_, lean_object* v_flag_3298_){
_start:
{
uint8_t v_flag_boxed_3299_; lean_object* v_res_3300_; 
v_flag_boxed_3299_ = lean_unbox(v_flag_3298_);
v_res_3300_ = l_Lean_Elab_enableInfoTree(v_m_3296_, v_inst_3297_, v_flag_boxed_3299_);
return v_res_3300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__0(lean_object* v_x_3301_){
_start:
{
lean_object* v_fst_3302_; 
v_fst_3302_ = lean_ctor_get(v_x_3301_, 0);
lean_inc(v_fst_3302_);
return v_fst_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__0___boxed(lean_object* v_x_3303_){
_start:
{
lean_object* v_res_3304_; 
v_res_3304_ = l_Lean_Elab_withEnableInfoTree___redArg___lam__0(v_x_3303_);
lean_dec_ref(v_x_3303_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__1(lean_object* v_x_3305_, lean_object* v_____r_3306_){
_start:
{
lean_inc(v_x_3305_);
return v_x_3305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__1___boxed(lean_object* v_x_3307_, lean_object* v_____r_3308_){
_start:
{
lean_object* v_res_3309_; 
v_res_3309_ = l_Lean_Elab_withEnableInfoTree___redArg___lam__1(v_x_3307_, v_____r_3308_);
lean_dec(v_x_3307_);
return v_res_3309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__2(lean_object* v___x_3310_, lean_object* v_x_3311_){
_start:
{
lean_inc(v___x_3310_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__2___boxed(lean_object* v___x_3312_, lean_object* v_x_3313_){
_start:
{
lean_object* v_res_3314_; 
v_res_3314_ = l_Lean_Elab_withEnableInfoTree___redArg___lam__2(v___x_3312_, v_x_3313_);
lean_dec(v_x_3313_);
lean_dec(v___x_3312_);
return v_res_3314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__3(lean_object* v_toFunctor_3315_, lean_object* v_inst_3316_, uint8_t v_flag_3317_, lean_object* v_toBind_3318_, lean_object* v___f_3319_, lean_object* v_inst_3320_, lean_object* v___f_3321_, lean_object* v_____do__lift_3322_){
_start:
{
uint8_t v_enabled_3323_; lean_object* v_map_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___f_3328_; lean_object* v_y_3329_; lean_object* v___x_3330_; 
v_enabled_3323_ = lean_ctor_get_uint8(v_____do__lift_3322_, sizeof(void*)*3);
v_map_3324_ = lean_ctor_get(v_toFunctor_3315_, 0);
lean_inc(v_map_3324_);
lean_dec_ref(v_toFunctor_3315_);
lean_inc_ref(v_inst_3316_);
v___x_3325_ = l_Lean_Elab_enableInfoTree___redArg(v_inst_3316_, v_flag_3317_);
v___x_3326_ = lean_apply_4(v_toBind_3318_, lean_box(0), lean_box(0), v___x_3325_, v___f_3319_);
v___x_3327_ = l_Lean_Elab_enableInfoTree___redArg(v_inst_3316_, v_enabled_3323_);
v___f_3328_ = lean_alloc_closure((void*)(l_Lean_Elab_withEnableInfoTree___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_3328_, 0, v___x_3327_);
v_y_3329_ = lean_apply_4(v_inst_3320_, lean_box(0), lean_box(0), v___x_3326_, v___f_3328_);
v___x_3330_ = lean_apply_4(v_map_3324_, lean_box(0), lean_box(0), v___f_3321_, v_y_3329_);
return v___x_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___lam__3___boxed(lean_object* v_toFunctor_3331_, lean_object* v_inst_3332_, lean_object* v_flag_3333_, lean_object* v_toBind_3334_, lean_object* v___f_3335_, lean_object* v_inst_3336_, lean_object* v___f_3337_, lean_object* v_____do__lift_3338_){
_start:
{
uint8_t v_flag_boxed_3339_; lean_object* v_res_3340_; 
v_flag_boxed_3339_ = lean_unbox(v_flag_3333_);
v_res_3340_ = l_Lean_Elab_withEnableInfoTree___redArg___lam__3(v_toFunctor_3331_, v_inst_3332_, v_flag_boxed_3339_, v_toBind_3334_, v___f_3335_, v_inst_3336_, v___f_3337_, v_____do__lift_3338_);
lean_dec_ref(v_____do__lift_3338_);
return v_res_3340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg(lean_object* v_inst_3342_, lean_object* v_inst_3343_, lean_object* v_inst_3344_, uint8_t v_flag_3345_, lean_object* v_x_3346_){
_start:
{
lean_object* v_toApplicative_3347_; lean_object* v_toBind_3348_; lean_object* v_getInfoState_3349_; lean_object* v_toFunctor_3350_; lean_object* v___f_3351_; lean_object* v___f_3352_; lean_object* v___x_3353_; lean_object* v___f_3354_; lean_object* v___x_3355_; 
v_toApplicative_3347_ = lean_ctor_get(v_inst_3342_, 0);
lean_inc_ref(v_toApplicative_3347_);
v_toBind_3348_ = lean_ctor_get(v_inst_3342_, 1);
lean_inc_n(v_toBind_3348_, 2);
lean_dec_ref(v_inst_3342_);
v_getInfoState_3349_ = lean_ctor_get(v_inst_3343_, 0);
lean_inc(v_getInfoState_3349_);
v_toFunctor_3350_ = lean_ctor_get(v_toApplicative_3347_, 0);
lean_inc_ref(v_toFunctor_3350_);
lean_dec_ref(v_toApplicative_3347_);
v___f_3351_ = ((lean_object*)(l_Lean_Elab_withEnableInfoTree___redArg___closed__0));
v___f_3352_ = lean_alloc_closure((void*)(l_Lean_Elab_withEnableInfoTree___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_3352_, 0, v_x_3346_);
v___x_3353_ = lean_box(v_flag_3345_);
v___f_3354_ = lean_alloc_closure((void*)(l_Lean_Elab_withEnableInfoTree___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_3354_, 0, v_toFunctor_3350_);
lean_closure_set(v___f_3354_, 1, v_inst_3343_);
lean_closure_set(v___f_3354_, 2, v___x_3353_);
lean_closure_set(v___f_3354_, 3, v_toBind_3348_);
lean_closure_set(v___f_3354_, 4, v___f_3352_);
lean_closure_set(v___f_3354_, 5, v_inst_3344_);
lean_closure_set(v___f_3354_, 6, v___f_3351_);
v___x_3355_ = lean_apply_4(v_toBind_3348_, lean_box(0), lean_box(0), v_getInfoState_3349_, v___f_3354_);
return v___x_3355_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___redArg___boxed(lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_inst_3358_, lean_object* v_flag_3359_, lean_object* v_x_3360_){
_start:
{
uint8_t v_flag_boxed_3361_; lean_object* v_res_3362_; 
v_flag_boxed_3361_ = lean_unbox(v_flag_3359_);
v_res_3362_ = l_Lean_Elab_withEnableInfoTree___redArg(v_inst_3356_, v_inst_3357_, v_inst_3358_, v_flag_boxed_3361_, v_x_3360_);
return v_res_3362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree(lean_object* v_m_3363_, lean_object* v_00_u03b1_3364_, lean_object* v_inst_3365_, lean_object* v_inst_3366_, lean_object* v_inst_3367_, uint8_t v_flag_3368_, lean_object* v_x_3369_){
_start:
{
lean_object* v___x_3370_; 
v___x_3370_ = l_Lean_Elab_withEnableInfoTree___redArg(v_inst_3365_, v_inst_3366_, v_inst_3367_, v_flag_3368_, v_x_3369_);
return v___x_3370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_withEnableInfoTree___boxed(lean_object* v_m_3371_, lean_object* v_00_u03b1_3372_, lean_object* v_inst_3373_, lean_object* v_inst_3374_, lean_object* v_inst_3375_, lean_object* v_flag_3376_, lean_object* v_x_3377_){
_start:
{
uint8_t v_flag_boxed_3378_; lean_object* v_res_3379_; 
v_flag_boxed_3378_ = lean_unbox(v_flag_3376_);
v_res_3379_ = l_Lean_Elab_withEnableInfoTree(v_m_3371_, v_00_u03b1_3372_, v_inst_3373_, v_inst_3374_, v_inst_3375_, v_flag_boxed_3378_, v_x_3377_);
return v_res_3379_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___redArg___lam__0(lean_object* v_toPure_3380_, lean_object* v_____do__lift_3381_){
_start:
{
lean_object* v_trees_3382_; lean_object* v___x_3383_; 
v_trees_3382_ = lean_ctor_get(v_____do__lift_3381_, 2);
lean_inc_ref(v_trees_3382_);
lean_dec_ref(v_____do__lift_3381_);
v___x_3383_ = lean_apply_2(v_toPure_3380_, lean_box(0), v_trees_3382_);
return v___x_3383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees___redArg(lean_object* v_inst_3384_, lean_object* v_inst_3385_){
_start:
{
lean_object* v_toApplicative_3386_; lean_object* v_toBind_3387_; lean_object* v_getInfoState_3388_; lean_object* v_toPure_3389_; lean_object* v___f_3390_; lean_object* v___x_3391_; 
v_toApplicative_3386_ = lean_ctor_get(v_inst_3385_, 0);
lean_inc_ref(v_toApplicative_3386_);
v_toBind_3387_ = lean_ctor_get(v_inst_3385_, 1);
lean_inc(v_toBind_3387_);
lean_dec_ref(v_inst_3385_);
v_getInfoState_3388_ = lean_ctor_get(v_inst_3384_, 0);
lean_inc(v_getInfoState_3388_);
lean_dec_ref(v_inst_3384_);
v_toPure_3389_ = lean_ctor_get(v_toApplicative_3386_, 1);
lean_inc(v_toPure_3389_);
lean_dec_ref(v_toApplicative_3386_);
v___f_3390_ = lean_alloc_closure((void*)(l_Lean_Elab_getInfoTrees___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3390_, 0, v_toPure_3389_);
v___x_3391_ = lean_apply_4(v_toBind_3387_, lean_box(0), lean_box(0), v_getInfoState_3388_, v___f_3390_);
return v___x_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_getInfoTrees(lean_object* v_m_3392_, lean_object* v_inst_3393_, lean_object* v_inst_3394_){
_start:
{
lean_object* v___x_3395_; 
v___x_3395_ = l_Lean_Elab_getInfoTrees___redArg(v_inst_3393_, v_inst_3394_);
return v___x_3395_;
}
}
lean_object* runtime_initialize_Lean_Elab_InfoTree_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_PPGoal(uint8_t builtin);
lean_object* runtime_initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Format_Macro(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_InfoTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_InfoTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PPGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_InfoTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_InfoTree_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_PPGoal(uint8_t builtin);
lean_object* initialize_Lean_ReservedNameAction(uint8_t builtin);
lean_object* initialize_Init_Data_Format_Macro(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_InfoTree_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_InfoTree_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_PPGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ReservedNameAction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Format_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_InfoTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_InfoTree_Main(builtin);
}
#ifdef __cplusplus
}
#endif
