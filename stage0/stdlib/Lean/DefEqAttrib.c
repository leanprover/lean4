// Lean compiler output
// Module: Lean.DefEqAttrib
// Imports: public import Lean.Meta.Basic import Lean.Meta.Check import Lean.Meta.WHNF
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
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_inlineExpr(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_Meta_smartUnfolding;
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLazyM(lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "defeqAttrib"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "useBackward"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(19, 237, 34, 130, 157, 80, 121, 174)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(230, 152, 155, 26, 74, 169, 34, 62)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 295, .m_capacity = 295, .m_length = 294, .m_data = "When true, `dsimp` also uses theorems tagged `@[backward_defeq]`, i.e. theorems inferred to be rfl only at default (not instance) transparency. Set this locally (e.g. `set_option backward.defeqAttrib.useBackward true in ...`) to restore the pre-stricter-inference behavior for a specific proof."};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(244, 198, 114, 201, 97, 27, 16, 197)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(150, 188, 13, 64, 239, 38, 217, 135)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(167, 236, 163, 127, 155, 208, 160, 151)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_backward_defeqAttrib_useBackward;
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0;
static lean_once_cell_t l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1;
static lean_once_cell_t l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__1 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "Not a definitional equality: the conclusion should be an equality, but is"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_validateDefEqAttr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "Not a definitional equality: the left-hand side"};
static const lean_object* l_Lean_validateDefEqAttr___lam__0___closed__0 = (const lean_object*)&l_Lean_validateDefEqAttr___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_validateDefEqAttr___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___lam__0___closed__1;
static const lean_string_object l_Lean_validateDefEqAttr___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "\nis not definitionally equal to the right-hand side"};
static const lean_object* l_Lean_validateDefEqAttr___lam__0___closed__2 = (const lean_object*)&l_Lean_validateDefEqAttr___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_validateDefEqAttr___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___lam__0___closed__3;
static const lean_string_object l_Lean_validateDefEqAttr___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 149, .m_capacity = 149, .m_length = 148, .m_data = "This theorem is exported from the current module. This requires that all definitions that need to be unfolded to prove this theorem must be exposed."};
static const lean_object* l_Lean_validateDefEqAttr___lam__0___closed__4 = (const lean_object*)&l_Lean_validateDefEqAttr___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_validateDefEqAttr___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___lam__0___closed__5;
static lean_once_cell_t l_Lean_validateDefEqAttr___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___lam__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_validateDefEqAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_validateDefEqAttr___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_validateDefEqAttr___closed__0 = (const lean_object*)&l_Lean_validateDefEqAttr___closed__0_value;
static const lean_ctor_object l_Lean_validateDefEqAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_validateDefEqAttr___closed__1 = (const lean_object*)&l_Lean_validateDefEqAttr___closed__1_value;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_validateDefEqAttr___closed__2;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__3;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__4;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__5;
static const lean_array_object l_Lean_validateDefEqAttr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_validateDefEqAttr___closed__6 = (const lean_object*)&l_Lean_validateDefEqAttr___closed__6_value;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__7;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__8;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__9;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__10;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__11;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__12;
static lean_once_cell_t l_Lean_validateDefEqAttr___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_validateDefEqAttr___closed__13;
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "backward_defeq"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(37, 46, 228, 223, 90, 62, 127, 172)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 163, .m_capacity = 163, .m_length = 162, .m_data = "mark theorem as a definitional equality under the permissive pre-stricter-inference rules, used by `dsimp` when `set_option backward.defeqAttrib.useBackward true`"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_validateDefEqAttr___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "backwardDefeqAttr"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(81, 46, 119, 95, 12, 24, 171, 201)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 3}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_backwardDefeqAttr;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 862, .m_capacity = 862, .m_length = 861, .m_data = "Marks a theorem as a definitional equality under the permissive transparency rules that\npredated the stricter `@[defeq]` inference (i.e. an equality that holds at `.default` or\n`.all` transparency, but possibly not at `.instances` transparency as required by `dsimp`).\n\nSuch theorems are inferred automatically by `inferDefEqAttr`: any theorem that the old\n`:= rfl` inference would have accepted is tagged `@[backward_defeq]`, and additionally\ntagged `@[defeq]` when it also passes the stricter check at instance transparency.\n\n`dsimp` ignores `@[backward_defeq]` theorems by default. Setting\n`set_option backward.defeqAttrib.useBackward true` (typically scoped to a single proof\nwith `set_option ... in`) makes `dsimp` treat them like `@[defeq]` theorems, which\nprovides a local backwards-compatibility escape hatch for proofs broken by the stricter\ninference."};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(73) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(94) << 1) | 1)),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(89) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(89) << 1) | 1)),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(36) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__6_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "defeq"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(78, 220, 195, 245, 59, 218, 252, 66)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "mark theorem as a definitional equality, to be used by `dsimp`"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "defeqAttr"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__4_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 101, 216, 69, 252, 98, 163, 179)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_defeqAttr;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 774, .m_capacity = 774, .m_length = 773, .m_data = "Marks the theorem as a definitional equality that can be used by `dsimp`.\n\nThe theorem must be an equality that holds at `.implicit` transparency. A theorem\nwith a definition that is (syntactically) `:= rfl` is implicitly marked `@[defeq]`\n(and also `@[backward_defeq]`, since the latter is a superset); write `:= (rfl)`\ninstead to suppress this.\n\nThe attribute should be given before a `@[simp]` attribute to have effect.\n\nWhen using the module system, an exported theorem can only be `@[defeq]` if all\ndefinitions that need to be unfolded to prove the theorem are exported and exposed.\n\nTagging a theorem with `@[defeq]` automatically also tags it with `@[backward_defeq]`,\nmaintaining the invariant that `@[defeq]` theorems form a subset of `@[backward_defeq]`\ntheorems."};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(96) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(122) << 1) | 1)),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(34) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(114) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(114) << 1) | 1)),((lean_object*)(((size_t)(28) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(28) << 1) | 1))}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___boxed(lean_object*);
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__0 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1_value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__2 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__3 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__3_value;
static const lean_string_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__4 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__4_value;
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5_value_aux_0),((lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(220, 149, 144, 59, 77, 93, 25, 217)}};
static const lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5 = (const lean_object*)&l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_inferDefEqAttr___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Theorem "};
static const lean_object* l_Lean_inferDefEqAttr___lam__1___closed__0 = (const lean_object*)&l_Lean_inferDefEqAttr___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_inferDefEqAttr___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_inferDefEqAttr___lam__1___closed__1;
static const lean_string_object l_Lean_inferDefEqAttr___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = " has a `rfl`-proof but could not be validated as a definitional equality:"};
static const lean_object* l_Lean_inferDefEqAttr___lam__1___closed__2 = (const lean_object*)&l_Lean_inferDefEqAttr___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_inferDefEqAttr___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_inferDefEqAttr___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_inferDefEqAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_inferDefEqAttr___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_inferDefEqAttr___closed__0 = (const lean_object*)&l_Lean_inferDefEqAttr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_));
v___x_43_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__7_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4__spec__0(v___x_41_, v___x_42_, v___x_43_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4____boxed(lean_object* v_a_46_){
_start:
{
lean_object* v_res_47_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4_();
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0(lean_object* v_opts_48_, lean_object* v_opt_49_){
_start:
{
lean_object* v_name_50_; lean_object* v_defValue_51_; lean_object* v_map_52_; lean_object* v___x_53_; 
v_name_50_ = lean_ctor_get(v_opt_49_, 0);
v_defValue_51_ = lean_ctor_get(v_opt_49_, 1);
v_map_52_ = lean_ctor_get(v_opts_48_, 0);
v___x_53_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_52_, v_name_50_);
if (!lean_is_scalar(v___x_53_))
{
lean_object* v_val_54_; 
v_val_54_ = lean_ctor_get(v___x_53_, 0);
lean_inc(v_val_54_);
lean_dec_ref_known(v___x_53_, 1);
if (lean_obj_tag(v_val_54_) == 3)
{
lean_object* v_v_55_; 
v_v_55_ = lean_ctor_get(v_val_54_, 0);
lean_inc(v_v_55_);
lean_dec_ref_known(v_val_54_, 1);
return v_v_55_;
}
else
{
lean_dec(v_val_54_);
lean_inc(v_defValue_51_);
return v_defValue_51_;
}
}
else
{
lean_inc(v_defValue_51_);
return v_defValue_51_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0___boxed(lean_object* v_opts_56_, lean_object* v_opt_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0(v_opts_56_, v_opt_57_);
lean_dec_ref(v_opt_57_);
lean_dec_ref(v_opts_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1(lean_object* v_o_62_, lean_object* v_k_63_, uint8_t v_v_64_){
_start:
{
lean_object* v_map_65_; uint8_t v_hasTrace_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_80_; 
v_map_65_ = lean_ctor_get(v_o_62_, 0);
v_hasTrace_66_ = lean_ctor_get_uint8(v_o_62_, sizeof(void*)*1);
v_isSharedCheck_80_ = !lean_is_exclusive(v_o_62_);
if (v_isSharedCheck_80_ == 0)
{
v___x_68_ = v_o_62_;
v_isShared_69_ = v_isSharedCheck_80_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_map_65_);
lean_dec(v_o_62_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_80_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_70_, 0, v_v_64_);
lean_inc(v_k_63_);
v___x_71_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_63_, v___x_70_, v_map_65_);
if (v_hasTrace_66_ == 0)
{
lean_object* v___x_72_; uint8_t v___x_73_; lean_object* v___x_75_; 
v___x_72_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__1));
v___x_73_ = l_Lean_Name_isPrefixOf(v___x_72_, v_k_63_);
lean_dec(v_k_63_);
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 0, v___x_71_);
v___x_75_ = v___x_68_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v___x_71_);
v___x_75_ = v_reuseFailAlloc_76_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
lean_ctor_set_uint8(v___x_75_, sizeof(void*)*1, v___x_73_);
return v___x_75_;
}
}
else
{
lean_object* v___x_78_; 
lean_dec(v_k_63_);
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 0, v___x_71_);
v___x_78_ = v___x_68_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_79_; 
v_reuseFailAlloc_79_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_79_, 0, v___x_71_);
lean_ctor_set_uint8(v_reuseFailAlloc_79_, sizeof(void*)*1, v_hasTrace_66_);
v___x_78_ = v_reuseFailAlloc_79_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
return v___x_78_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___boxed(lean_object* v_o_81_, lean_object* v_k_82_, lean_object* v_v_83_){
_start:
{
uint8_t v_v_boxed_84_; lean_object* v_res_85_; 
v_v_boxed_84_ = lean_unbox(v_v_83_);
v_res_85_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1(v_o_81_, v_k_82_, v_v_boxed_84_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1(lean_object* v_opts_86_, lean_object* v_opt_87_, uint8_t v_val_88_){
_start:
{
lean_object* v_name_89_; lean_object* v___x_90_; 
v_name_89_ = lean_ctor_get(v_opt_87_, 0);
lean_inc(v_name_89_);
lean_dec_ref(v_opt_87_);
v___x_90_ = l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1(v_opts_86_, v_name_89_, v_val_88_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1___boxed(lean_object* v_opts_91_, lean_object* v_opt_92_, lean_object* v_val_93_){
_start:
{
uint8_t v_val_boxed_94_; lean_object* v_res_95_; 
v_val_boxed_94_ = lean_unbox(v_val_93_);
v_res_95_ = l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1(v_opts_91_, v_opt_92_, v_val_boxed_94_);
return v_res_95_;
}
}
static lean_object* _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0(void){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_96_;
}
}
static lean_object* _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_97_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0);
v___x_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
return v___x_98_;
}
}
static lean_object* _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2(void){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_99_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1);
v___x_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
lean_ctor_set(v___x_100_, 1, v___x_99_);
return v___x_100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful(lean_object* v_e1_101_, lean_object* v_e2_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v___y_109_; lean_object* v___y_115_; lean_object* v___y_116_; lean_object* v___y_117_; lean_object* v_toCold_142_; lean_object* v_currRecDepth_143_; lean_object* v_ref_144_; uint8_t v_suppressElabErrors_145_; uint8_t v_checkDeprecated_146_; uint8_t v_isRecordingDeps_147_; lean_object* v_fileName_148_; lean_object* v_fileMap_149_; lean_object* v_options_150_; lean_object* v_currNamespace_151_; lean_object* v_openDecls_152_; lean_object* v_initHeartbeats_153_; lean_object* v_maxHeartbeats_154_; lean_object* v_quotContext_155_; lean_object* v_currMacroScope_156_; lean_object* v_cancelTk_x3f_157_; lean_object* v_inheritedTraceOptions_158_; uint8_t v___x_159_; lean_object* v___y_161_; uint16_t v___y_162_; lean_object* v_fileName_163_; lean_object* v_fileMap_164_; lean_object* v_currNamespace_165_; lean_object* v_openDecls_166_; lean_object* v_initHeartbeats_167_; lean_object* v_maxHeartbeats_168_; lean_object* v_quotContext_169_; lean_object* v_currMacroScope_170_; lean_object* v_cancelTk_x3f_171_; lean_object* v_inheritedTraceOptions_172_; lean_object* v_currRecDepth_173_; lean_object* v_ref_174_; uint8_t v_suppressElabErrors_175_; uint8_t v_checkDeprecated_176_; uint8_t v_isRecordingDeps_177_; lean_object* v___y_178_; lean_object* v___y_202_; uint8_t v___y_203_; uint16_t v___y_204_; lean_object* v___y_227_; 
v_toCold_142_ = lean_ctor_get(v_a_105_, 0);
v_currRecDepth_143_ = lean_ctor_get(v_a_105_, 1);
v_ref_144_ = lean_ctor_get(v_a_105_, 2);
v_suppressElabErrors_145_ = lean_ctor_get_uint8(v_a_105_, sizeof(void*)*3 + 2);
v_checkDeprecated_146_ = lean_ctor_get_uint8(v_a_105_, sizeof(void*)*3 + 3);
v_isRecordingDeps_147_ = lean_ctor_get_uint8(v_a_105_, sizeof(void*)*3 + 4);
v_fileName_148_ = lean_ctor_get(v_toCold_142_, 0);
v_fileMap_149_ = lean_ctor_get(v_toCold_142_, 1);
v_options_150_ = lean_ctor_get(v_toCold_142_, 2);
v_currNamespace_151_ = lean_ctor_get(v_toCold_142_, 4);
v_openDecls_152_ = lean_ctor_get(v_toCold_142_, 5);
v_initHeartbeats_153_ = lean_ctor_get(v_toCold_142_, 6);
v_maxHeartbeats_154_ = lean_ctor_get(v_toCold_142_, 7);
v_quotContext_155_ = lean_ctor_get(v_toCold_142_, 8);
v_currMacroScope_156_ = lean_ctor_get(v_toCold_142_, 9);
v_cancelTk_x3f_157_ = lean_ctor_get(v_toCold_142_, 10);
v_inheritedTraceOptions_158_ = lean_ctor_get(v_toCold_142_, 11);
v___x_159_ = 1;
if (v_isRecordingDeps_147_ == 0)
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = l_Lean_Meta_smartUnfolding;
lean_inc_ref(v_options_150_);
v___x_239_ = l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1(v_options_150_, v___x_238_, v_isRecordingDeps_147_);
v___y_227_ = v___x_239_;
goto v___jp_226_;
}
else
{
lean_object* v___x_240_; 
lean_inc_ref(v_options_150_);
v___x_240_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_150_);
v___y_227_ = v___x_240_;
goto v___jp_226_;
}
v___jp_108_:
{
if (lean_ptr_tag(v___y_109_) == 0)
{
lean_object* v_a_110_; uint8_t v_tag_111_; 
v_a_110_ = lean_ctor_get(v___y_109_, 0);
lean_inc(v_a_110_);
lean_dec_ref_known(v___y_109_, 1);
v_tag_111_ = 0;
struct lean_results_1 _res = {v_a_110_, v_tag_111_};
return _res;
}
else
{
lean_object* v_a_112_; uint8_t v_tag_113_; 
v_a_112_ = lean_ctor_get(v___y_109_, 0);
lean_inc(v_a_112_);
lean_dec_ref_known(v___y_109_, 1);
v_tag_113_ = 1;
struct lean_results_1 _res = {v_a_112_, v_tag_113_};
return _res;
}
}
v___jp_114_:
{
if (lean_ptr_tag(v___y_117_) == 0)
{
lean_object* v_a_118_; uint8_t v___x_119_; 
v_a_118_ = lean_ctor_get(v___y_117_, 0);
lean_inc(v_a_118_);
lean_dec_ref_known(v___y_117_, 1);
v___x_119_ = lean_unbox(v_a_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; uint8_t v_transparency_121_; uint8_t v___x_122_; uint8_t v___x_123_; 
lean_dec(v_a_118_);
v___x_120_ = l_Lean_Meta_Context_config(v_a_103_);
v_transparency_121_ = lean_ctor_get_uint8(v___x_120_, 9);
lean_dec_ref(v___x_120_);
v___x_122_ = 0;
v___x_123_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v_keyedConfig_124_; uint8_t v_trackZetaDelta_125_; lean_object* v_zetaDeltaSet_126_; lean_object* v_lctx_127_; lean_object* v_localInstances_128_; lean_object* v_defEqCtx_x3f_129_; lean_object* v_synthPendingDepth_130_; lean_object* v_customCanUnfoldPredicate_x3f_131_; uint8_t v_univApprox_132_; uint8_t v_inTypeClassResolution_133_; uint8_t v_cacheInferType_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; 
v_keyedConfig_124_ = lean_ctor_get(v_a_103_, 0);
v_trackZetaDelta_125_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7);
v_zetaDeltaSet_126_ = lean_ctor_get(v_a_103_, 1);
v_lctx_127_ = lean_ctor_get(v_a_103_, 2);
v_localInstances_128_ = lean_ctor_get(v_a_103_, 3);
v_defEqCtx_x3f_129_ = lean_ctor_get(v_a_103_, 4);
v_synthPendingDepth_130_ = lean_ctor_get(v_a_103_, 5);
v_customCanUnfoldPredicate_x3f_131_ = lean_ctor_get(v_a_103_, 6);
v_univApprox_132_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_133_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 2);
v_cacheInferType_134_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_124_);
v___x_135_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_122_, v_keyedConfig_124_);
lean_inc(v_customCanUnfoldPredicate_x3f_131_);
lean_inc(v_synthPendingDepth_130_);
lean_inc(v_defEqCtx_x3f_129_);
lean_inc_ref(v_localInstances_128_);
lean_inc_ref(v_lctx_127_);
lean_inc(v_zetaDeltaSet_126_);
v___x_136_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_136_, 0, v___x_135_);
lean_ctor_set(v___x_136_, 1, v_zetaDeltaSet_126_);
lean_ctor_set(v___x_136_, 2, v_lctx_127_);
lean_ctor_set(v___x_136_, 3, v_localInstances_128_);
lean_ctor_set(v___x_136_, 4, v_defEqCtx_x3f_129_);
lean_ctor_set(v___x_136_, 5, v_synthPendingDepth_130_);
lean_ctor_set(v___x_136_, 6, v_customCanUnfoldPredicate_x3f_131_);
lean_ctor_set_uint8(v___x_136_, sizeof(void*)*7, v_trackZetaDelta_125_);
lean_ctor_set_uint8(v___x_136_, sizeof(void*)*7 + 1, v_univApprox_132_);
lean_ctor_set_uint8(v___x_136_, sizeof(void*)*7 + 2, v_inTypeClassResolution_133_);
lean_ctor_set_uint8(v___x_136_, sizeof(void*)*7 + 3, v_cacheInferType_134_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e1_101_, v_e2_102_, v___x_136_, v_a_104_, v___y_115_, v___y_116_);
v___x_137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_137_, 0, _res.v0);
}
lean_dec_ref(v___y_115_);
lean_dec_ref_known(v___x_136_, 7);
v___y_109_ = v___x_137_;
goto v___jp_108_;
}
else
{
lean_object* v___x_138_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e1_101_, v_e2_102_, v_a_103_, v_a_104_, v___y_115_, v___y_116_);
v___x_138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_138_, 0, _res.v0);
}
lean_dec_ref(v___y_115_);
v___y_109_ = v___x_138_;
goto v___jp_108_;
}
}
else
{
uint8_t v_tag_139_; 
lean_dec_ref(v___y_115_);
lean_dec_ref(v_e2_102_);
lean_dec_ref(v_e1_101_);
v_tag_139_ = 0;
struct lean_results_1 _res = {v_a_118_, v_tag_139_};
return _res;
}
}
else
{
lean_object* v_a_140_; uint8_t v_tag_141_; 
lean_dec_ref(v___y_115_);
lean_dec_ref(v_e2_102_);
lean_dec_ref(v_e1_101_);
v_a_140_ = lean_ctor_get(v___y_117_, 0);
lean_inc(v_a_140_);
lean_dec_ref_known(v___y_117_, 1);
v_tag_141_ = 1;
struct lean_results_1 _res = {v_a_140_, v_tag_141_};
return _res;
}
}
v___jp_160_:
{
lean_object* v___x_179_; uint8_t v_transparency_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_179_ = l_Lean_Meta_Context_config(v_a_103_);
v_transparency_180_ = lean_ctor_get_uint8(v___x_179_, 9);
lean_dec_ref(v___x_179_);
v___x_181_ = l_Lean_maxRecDepth;
v___x_182_ = l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0(v___y_161_, v___x_181_);
v___x_183_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_183_, 0, v_fileName_163_);
lean_ctor_set(v___x_183_, 1, v_fileMap_164_);
lean_ctor_set(v___x_183_, 2, v___y_161_);
lean_ctor_set(v___x_183_, 3, v___x_182_);
lean_ctor_set(v___x_183_, 4, v_currNamespace_165_);
lean_ctor_set(v___x_183_, 5, v_openDecls_166_);
lean_ctor_set(v___x_183_, 6, v_initHeartbeats_167_);
lean_ctor_set(v___x_183_, 7, v_maxHeartbeats_168_);
lean_ctor_set(v___x_183_, 8, v_quotContext_169_);
lean_ctor_set(v___x_183_, 9, v_currMacroScope_170_);
lean_ctor_set(v___x_183_, 10, v_cancelTk_x3f_171_);
lean_ctor_set(v___x_183_, 11, v_inheritedTraceOptions_172_);
lean_inc(v_ref_174_);
lean_inc(v_currRecDepth_173_);
v___x_184_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_184_, 0, v___x_183_);
lean_ctor_set(v___x_184_, 1, v_currRecDepth_173_);
lean_ctor_set(v___x_184_, 2, v_ref_174_);
lean_ctor_set_uint16(v___x_184_, sizeof(void*)*3, v___y_162_);
lean_ctor_set_uint8(v___x_184_, sizeof(void*)*3 + 2, v_suppressElabErrors_175_);
lean_ctor_set_uint8(v___x_184_, sizeof(void*)*3 + 3, v_checkDeprecated_176_);
lean_ctor_set_uint8(v___x_184_, sizeof(void*)*3 + 4, v_isRecordingDeps_177_);
v___x_185_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_180_, v___x_159_);
if (v___x_185_ == 0)
{
lean_object* v_keyedConfig_186_; uint8_t v_trackZetaDelta_187_; lean_object* v_zetaDeltaSet_188_; lean_object* v_lctx_189_; lean_object* v_localInstances_190_; lean_object* v_defEqCtx_x3f_191_; lean_object* v_synthPendingDepth_192_; lean_object* v_customCanUnfoldPredicate_x3f_193_; uint8_t v_univApprox_194_; uint8_t v_inTypeClassResolution_195_; uint8_t v_cacheInferType_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v_keyedConfig_186_ = lean_ctor_get(v_a_103_, 0);
v_trackZetaDelta_187_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7);
v_zetaDeltaSet_188_ = lean_ctor_get(v_a_103_, 1);
v_lctx_189_ = lean_ctor_get(v_a_103_, 2);
v_localInstances_190_ = lean_ctor_get(v_a_103_, 3);
v_defEqCtx_x3f_191_ = lean_ctor_get(v_a_103_, 4);
v_synthPendingDepth_192_ = lean_ctor_get(v_a_103_, 5);
v_customCanUnfoldPredicate_x3f_193_ = lean_ctor_get(v_a_103_, 6);
v_univApprox_194_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_195_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 2);
v_cacheInferType_196_ = lean_ctor_get_uint8(v_a_103_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_186_);
v___x_197_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_159_, v_keyedConfig_186_);
lean_inc(v_customCanUnfoldPredicate_x3f_193_);
lean_inc(v_synthPendingDepth_192_);
lean_inc(v_defEqCtx_x3f_191_);
lean_inc_ref(v_localInstances_190_);
lean_inc_ref(v_lctx_189_);
lean_inc(v_zetaDeltaSet_188_);
v___x_198_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_198_, 0, v___x_197_);
lean_ctor_set(v___x_198_, 1, v_zetaDeltaSet_188_);
lean_ctor_set(v___x_198_, 2, v_lctx_189_);
lean_ctor_set(v___x_198_, 3, v_localInstances_190_);
lean_ctor_set(v___x_198_, 4, v_defEqCtx_x3f_191_);
lean_ctor_set(v___x_198_, 5, v_synthPendingDepth_192_);
lean_ctor_set(v___x_198_, 6, v_customCanUnfoldPredicate_x3f_193_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7, v_trackZetaDelta_187_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 1, v_univApprox_194_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 2, v_inTypeClassResolution_195_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*7 + 3, v_cacheInferType_196_);
lean_inc_ref(v_e2_102_);
lean_inc_ref(v_e1_101_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e1_101_, v_e2_102_, v___x_198_, v_a_104_, v___x_184_, v___y_178_);
v___x_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_199_, 0, _res.v0);
}
lean_dec_ref_known(v___x_198_, 7);
v___y_115_ = v___x_184_;
v___y_116_ = v___y_178_;
v___y_117_ = v___x_199_;
goto v___jp_114_;
}
else
{
lean_object* v___x_200_; 
lean_inc_ref(v_e2_102_);
lean_inc_ref(v_e1_101_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e1_101_, v_e2_102_, v_a_103_, v_a_104_, v___x_184_, v___y_178_);
v___x_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_200_, 0, _res.v0);
}
v___y_115_ = v___x_184_;
v___y_116_ = v___y_178_;
v___y_117_ = v___x_200_;
goto v___jp_114_;
}
}
v___jp_201_:
{
lean_object* v___x_205_; lean_object* v_env_206_; lean_object* v_nextMacroScope_207_; lean_object* v_ngen_208_; lean_object* v_auxDeclNGen_209_; lean_object* v_traceState_210_; lean_object* v_recordedDeps_211_; lean_object* v_messages_212_; lean_object* v_infoState_213_; lean_object* v_snapshotTasks_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_224_; 
v___x_205_ = lean_st_ref_take(v_a_106_);
v_env_206_ = lean_ctor_get(v___x_205_, 0);
v_nextMacroScope_207_ = lean_ctor_get(v___x_205_, 1);
v_ngen_208_ = lean_ctor_get(v___x_205_, 2);
v_auxDeclNGen_209_ = lean_ctor_get(v___x_205_, 3);
v_traceState_210_ = lean_ctor_get(v___x_205_, 4);
v_recordedDeps_211_ = lean_ctor_get(v___x_205_, 6);
v_messages_212_ = lean_ctor_get(v___x_205_, 7);
v_infoState_213_ = lean_ctor_get(v___x_205_, 8);
v_snapshotTasks_214_ = lean_ctor_get(v___x_205_, 9);
v_isSharedCheck_224_ = !lean_is_exclusive(v___x_205_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; 
v_unused_225_ = lean_ctor_get(v___x_205_, 5);
lean_dec(v_unused_225_);
v___x_216_ = v___x_205_;
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_snapshotTasks_214_);
lean_inc(v_infoState_213_);
lean_inc(v_messages_212_);
lean_inc(v_recordedDeps_211_);
lean_inc(v_traceState_210_);
lean_inc(v_auxDeclNGen_209_);
lean_inc(v_ngen_208_);
lean_inc(v_nextMacroScope_207_);
lean_inc(v_env_206_);
lean_dec(v___x_205_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_218_ = l_Lean_Kernel_enableDiag(v_env_206_, v___y_203_);
v___x_219_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 5, v___x_219_);
lean_ctor_set(v___x_216_, 0, v___x_218_);
v___x_221_ = v___x_216_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_218_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_nextMacroScope_207_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v_ngen_208_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v_auxDeclNGen_209_);
lean_ctor_set(v_reuseFailAlloc_223_, 4, v_traceState_210_);
lean_ctor_set(v_reuseFailAlloc_223_, 5, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_223_, 6, v_recordedDeps_211_);
lean_ctor_set(v_reuseFailAlloc_223_, 7, v_messages_212_);
lean_ctor_set(v_reuseFailAlloc_223_, 8, v_infoState_213_);
lean_ctor_set(v_reuseFailAlloc_223_, 9, v_snapshotTasks_214_);
v___x_221_ = v_reuseFailAlloc_223_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
lean_object* v___x_222_; 
v___x_222_ = lean_st_ref_put(v_a_106_, v___x_221_);
lean_inc_ref(v_inheritedTraceOptions_158_);
lean_inc(v_cancelTk_x3f_157_);
lean_inc(v_currMacroScope_156_);
lean_inc(v_quotContext_155_);
lean_inc(v_maxHeartbeats_154_);
lean_inc(v_initHeartbeats_153_);
lean_inc(v_openDecls_152_);
lean_inc(v_currNamespace_151_);
lean_inc_ref(v_fileMap_149_);
lean_inc_ref(v_fileName_148_);
v___y_161_ = v___y_202_;
v___y_162_ = v___y_204_;
v_fileName_163_ = v_fileName_148_;
v_fileMap_164_ = v_fileMap_149_;
v_currNamespace_165_ = v_currNamespace_151_;
v_openDecls_166_ = v_openDecls_152_;
v_initHeartbeats_167_ = v_initHeartbeats_153_;
v_maxHeartbeats_168_ = v_maxHeartbeats_154_;
v_quotContext_169_ = v_quotContext_155_;
v_currMacroScope_170_ = v_currMacroScope_156_;
v_cancelTk_x3f_171_ = v_cancelTk_x3f_157_;
v_inheritedTraceOptions_172_ = v_inheritedTraceOptions_158_;
v_currRecDepth_173_ = v_currRecDepth_143_;
v_ref_174_ = v_ref_144_;
v_suppressElabErrors_175_ = v_suppressElabErrors_145_;
v_checkDeprecated_176_ = v_checkDeprecated_146_;
v_isRecordingDeps_177_ = v_isRecordingDeps_147_;
v___y_178_ = v_a_106_;
goto v___jp_160_;
}
}
}
v___jp_226_:
{
uint16_t v___x_228_; lean_object* v___x_229_; lean_object* v_env_230_; uint8_t v___x_231_; uint16_t v___x_232_; uint16_t v___x_233_; uint16_t v___x_234_; uint8_t v___x_235_; 
v___x_228_ = l_Lean_OptionFlags_ofOptions(v___y_227_);
v___x_229_ = lean_st_ref_get(v_a_106_);
v_env_230_ = lean_ctor_get(v___x_229_, 0);
lean_inc_ref(v_env_230_);
lean_dec(v___x_229_);
v___x_231_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_230_);
lean_dec_ref(v_env_230_);
v___x_232_ = 512;
v___x_233_ = lean_uint16_land(v___x_228_, v___x_232_);
v___x_234_ = 0;
v___x_235_ = lean_uint16_dec_eq(v___x_233_, v___x_234_);
if (v___x_235_ == 0)
{
if (v___x_231_ == 0)
{
uint8_t v___x_236_; 
v___x_236_ = 1;
v___y_202_ = v___y_227_;
v___y_203_ = v___x_236_;
v___y_204_ = v___x_228_;
goto v___jp_201_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_158_);
lean_inc(v_cancelTk_x3f_157_);
lean_inc(v_currMacroScope_156_);
lean_inc(v_quotContext_155_);
lean_inc(v_maxHeartbeats_154_);
lean_inc(v_initHeartbeats_153_);
lean_inc(v_openDecls_152_);
lean_inc(v_currNamespace_151_);
lean_inc_ref(v_fileMap_149_);
lean_inc_ref(v_fileName_148_);
v___y_161_ = v___y_227_;
v___y_162_ = v___x_228_;
v_fileName_163_ = v_fileName_148_;
v_fileMap_164_ = v_fileMap_149_;
v_currNamespace_165_ = v_currNamespace_151_;
v_openDecls_166_ = v_openDecls_152_;
v_initHeartbeats_167_ = v_initHeartbeats_153_;
v_maxHeartbeats_168_ = v_maxHeartbeats_154_;
v_quotContext_169_ = v_quotContext_155_;
v_currMacroScope_170_ = v_currMacroScope_156_;
v_cancelTk_x3f_171_ = v_cancelTk_x3f_157_;
v_inheritedTraceOptions_172_ = v_inheritedTraceOptions_158_;
v_currRecDepth_173_ = v_currRecDepth_143_;
v_ref_174_ = v_ref_144_;
v_suppressElabErrors_175_ = v_suppressElabErrors_145_;
v_checkDeprecated_176_ = v_checkDeprecated_146_;
v_isRecordingDeps_177_ = v_isRecordingDeps_147_;
v___y_178_ = v_a_106_;
goto v___jp_160_;
}
}
else
{
if (v___x_231_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_158_);
lean_inc(v_cancelTk_x3f_157_);
lean_inc(v_currMacroScope_156_);
lean_inc(v_quotContext_155_);
lean_inc(v_maxHeartbeats_154_);
lean_inc(v_initHeartbeats_153_);
lean_inc(v_openDecls_152_);
lean_inc(v_currNamespace_151_);
lean_inc_ref(v_fileMap_149_);
lean_inc_ref(v_fileName_148_);
v___y_161_ = v___y_227_;
v___y_162_ = v___x_228_;
v_fileName_163_ = v_fileName_148_;
v_fileMap_164_ = v_fileMap_149_;
v_currNamespace_165_ = v_currNamespace_151_;
v_openDecls_166_ = v_openDecls_152_;
v_initHeartbeats_167_ = v_initHeartbeats_153_;
v_maxHeartbeats_168_ = v_maxHeartbeats_154_;
v_quotContext_169_ = v_quotContext_155_;
v_currMacroScope_170_ = v_currMacroScope_156_;
v_cancelTk_x3f_171_ = v_cancelTk_x3f_157_;
v_inheritedTraceOptions_172_ = v_inheritedTraceOptions_158_;
v_currRecDepth_173_ = v_currRecDepth_143_;
v_ref_174_ = v_ref_144_;
v_suppressElabErrors_175_ = v_suppressElabErrors_145_;
v_checkDeprecated_176_ = v_checkDeprecated_146_;
v_isRecordingDeps_177_ = v_isRecordingDeps_147_;
v___y_178_ = v_a_106_;
goto v___jp_160_;
}
else
{
uint8_t v___x_237_; 
v___x_237_ = 0;
v___y_202_ = v___y_227_;
v___y_203_ = v___x_237_;
v___y_204_ = v___x_228_;
goto v___jp_201_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___boxed(lean_object* v_e1_241_, lean_object* v_e2_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_){
_start:
{
lean_object* v_res_248_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful(v_e1_241_, v_e2_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec(v_a_246_);
lean_dec_ref(v_a_245_);
lean_dec(v_a_244_);
lean_dec_ref(v_a_243_);
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0(lean_object* v_k_249_, lean_object* v_b_250_, lean_object* v_c_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_){
_start:
{
lean_object* v___x_257_; 
lean_inc(v___y_255_);
lean_inc_ref(v___y_254_);
lean_inc(v___y_253_);
lean_inc_ref(v___y_252_);
v___x_257_ = lean_apply_7(v_k_249_, v_b_250_, v_c_251_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_257_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_257_);
lean_dec_ref(v___x_257_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0___boxed(lean_object* v_k_258_, lean_object* v_b_259_, lean_object* v_c_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0(v_k_258_, v_b_259_, v_c_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(lean_object* v_type_267_, lean_object* v_k_268_, uint8_t v_cleanupAnnotations_269_, uint8_t v_whnfType_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v___f_276_; lean_object* v___y_277_; uint8_t v___y_278_; 
v___f_276_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_276_, 0, v_k_268_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_267_, v___f_276_, v_cleanupAnnotations_269_, v_whnfType_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v___y_277_ = _res.v0;
v___y_278_ = _res.v1;
}
if (v___y_278_ == 0)
{
uint8_t v_tag_279_; 
v_tag_279_ = 0;
struct lean_results_1 _res = {v___y_277_, v_tag_279_};
return _res;
}
else
{
uint8_t v_tag_280_; 
v_tag_280_ = 1;
struct lean_results_1 _res = {v___y_277_, v_tag_280_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg___boxed(lean_object* v_type_281_, lean_object* v_k_282_, lean_object* v_cleanupAnnotations_283_, lean_object* v_whnfType_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_290_; uint8_t v_whnfType_boxed_291_; lean_object* v_res_292_; 
v_cleanupAnnotations_boxed_290_ = lean_unbox(v_cleanupAnnotations_283_);
v_whnfType_boxed_291_ = lean_unbox(v_whnfType_284_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(v_type_281_, v_k_282_, v_cleanupAnnotations_boxed_290_, v_whnfType_boxed_291_, v___y_285_, v___y_286_, v___y_287_, v___y_288_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1(lean_object* v_00_u03b1_293_, lean_object* v_type_294_, lean_object* v_k_295_, uint8_t v_cleanupAnnotations_296_, uint8_t v_whnfType_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(v_type_294_, v_k_295_, v_cleanupAnnotations_296_, v_whnfType_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___boxed(lean_object* v_00_u03b1_305_, lean_object* v_type_306_, lean_object* v_k_307_, lean_object* v_cleanupAnnotations_308_, lean_object* v_whnfType_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_315_; uint8_t v_whnfType_boxed_316_; lean_object* v_res_317_; 
v_cleanupAnnotations_boxed_315_ = lean_unbox(v_cleanupAnnotations_308_);
v_whnfType_boxed_316_ = lean_unbox(v_whnfType_309_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1(v_00_u03b1_305_, v_type_306_, v_k_307_, v_cleanupAnnotations_boxed_315_, v_whnfType_boxed_316_, v___y_310_, v___y_311_, v___y_312_, v___y_313_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0(lean_object* v_msgData_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v___x_324_; lean_object* v_env_325_; uint8_t v___x_326_; lean_object* v_env_327_; lean_object* v___x_328_; lean_object* v_toCold_329_; lean_object* v_mctx_330_; lean_object* v_lctx_331_; lean_object* v_options_332_; lean_object* v___x_333_; lean_object* v___x_334_; uint8_t v_tag_335_; 
v___x_324_ = lean_st_ref_get(v___y_322_);
v_env_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc_ref(v_env_325_);
lean_dec(v___x_324_);
v___x_326_ = 0;
v_env_327_ = l_Lean_Environment_setRecordingDeps(v_env_325_, v___x_326_);
v___x_328_ = lean_st_ref_get(v___y_320_);
v_toCold_329_ = lean_ctor_get(v___y_321_, 0);
v_mctx_330_ = lean_ctor_get(v___x_328_, 0);
lean_inc_ref(v_mctx_330_);
lean_dec(v___x_328_);
v_lctx_331_ = lean_ctor_get(v___y_319_, 2);
v_options_332_ = lean_ctor_get(v_toCold_329_, 2);
lean_inc_ref(v_options_332_);
lean_inc_ref(v_lctx_331_);
v___x_333_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_333_, 0, v_env_327_);
lean_ctor_set(v___x_333_, 1, v_mctx_330_);
lean_ctor_set(v___x_333_, 2, v_lctx_331_);
lean_ctor_set(v___x_333_, 3, v_options_332_);
v___x_334_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v_msgData_318_);
v_tag_335_ = 0;
struct lean_results_1 _res = {v___x_334_, v_tag_335_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0___boxed(lean_object* v_msgData_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0(v_msgData_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v___y_340_);
lean_dec_ref(v___y_339_);
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(lean_object* v_msg_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_ref_349_; lean_object* v___y_350_; uint8_t v___y_351_; lean_object* v___x_352_; uint8_t v_tag_353_; 
v_ref_349_ = lean_ctor_get(v___y_346_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0(v_msg_343_, v___y_344_, v___y_345_, v___y_346_, v___y_347_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
lean_inc(v_ref_349_);
v___x_352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_352_, 0, v_ref_349_);
lean_ctor_set(v___x_352_, 1, v___y_350_);
v_tag_353_ = 1;
struct lean_results_1 _res = {v___x_352_, v_tag_353_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg___boxed(lean_object* v_msg_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v_msg_354_, v___y_355_, v___y_356_, v___y_357_, v___y_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
lean_dec(v___y_356_);
lean_dec_ref(v___y_355_);
return v_res_360_;
}
}
static lean_object* _init_l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__2));
v___x_366_ = l_Lean_stringToMessageData(v___x_365_);
return v___x_366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0(lean_object* v_k_367_, lean_object* v_x_368_, lean_object* v_type_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = lean_whnf(v_type_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_a_376_);
lean_dec_ref_known(v___x_375_, 1);
v___x_377_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__1));
v___x_378_ = lean_unsigned_to_nat(3u);
v___x_379_ = l_Lean_Expr_isAppOfArity(v_a_376_, v___x_377_, v___x_378_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
lean_dec_ref(v_k_367_);
v___x_380_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3, &l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3_once, _init_l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__3);
v___x_381_ = lean_unsigned_to_nat(30u);
v___x_382_ = l_Lean_inlineExpr(v_a_376_, v___x_381_);
v___x_383_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_383_, 0, v___x_380_);
lean_ctor_set(v___x_383_, 1, v___x_382_);
return l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v___x_383_, v___y_370_, v___y_371_, v___y_372_, v___y_373_);
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_386_ = l_Lean_Expr_appFn_x21(v_a_376_);
v___x_387_ = l_Lean_Expr_appArg_x21(v___x_386_);
lean_dec_ref(v___x_386_);
v___x_388_ = l_Lean_Expr_appArg_x21(v_a_376_);
lean_dec(v_a_376_);
lean_inc(v___y_373_);
lean_inc_ref(v___y_372_);
lean_inc(v___y_371_);
lean_inc_ref(v___y_370_);
v___x_389_ = lean_apply_7(v_k_367_, v___x_387_, v___x_388_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_389_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_389_);
lean_dec_ref(v___x_389_);
return _res;
}
}
else
{
lean_object* v_a_390_; uint8_t v_tag_391_; 
lean_dec_ref(v_k_367_);
v_a_390_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_a_390_);
lean_dec_ref_known(v___x_375_, 1);
v_tag_391_ = 1;
struct lean_results_1 _res = {v_a_390_, v_tag_391_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___boxed(lean_object* v_k_392_, lean_object* v_x_393_, lean_object* v_type_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0(v_k_392_, v_x_393_, v_type_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec_ref(v_x_393_);
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(lean_object* v_type_401_, lean_object* v_k_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v___y_409_; lean_object* v___x_414_; uint8_t v_transparency_415_; lean_object* v___f_416_; uint8_t v___x_417_; uint8_t v___x_418_; uint8_t v___x_419_; 
v___x_414_ = l_Lean_Meta_Context_config(v_a_403_);
v_transparency_415_ = lean_ctor_get_uint8(v___x_414_, 9);
lean_dec_ref(v___x_414_);
v___f_416_ = lean_alloc_closure((void*)(l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_416_, 0, v_k_402_);
v___x_417_ = 0;
v___x_418_ = 0;
v___x_419_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_415_, v___x_417_);
if (v___x_419_ == 0)
{
lean_object* v_keyedConfig_420_; uint8_t v_trackZetaDelta_421_; lean_object* v_zetaDeltaSet_422_; lean_object* v_lctx_423_; lean_object* v_localInstances_424_; lean_object* v_defEqCtx_x3f_425_; lean_object* v_synthPendingDepth_426_; lean_object* v_customCanUnfoldPredicate_x3f_427_; uint8_t v_univApprox_428_; uint8_t v_inTypeClassResolution_429_; uint8_t v_cacheInferType_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v_keyedConfig_420_ = lean_ctor_get(v_a_403_, 0);
v_trackZetaDelta_421_ = lean_ctor_get_uint8(v_a_403_, sizeof(void*)*7);
v_zetaDeltaSet_422_ = lean_ctor_get(v_a_403_, 1);
v_lctx_423_ = lean_ctor_get(v_a_403_, 2);
v_localInstances_424_ = lean_ctor_get(v_a_403_, 3);
v_defEqCtx_x3f_425_ = lean_ctor_get(v_a_403_, 4);
v_synthPendingDepth_426_ = lean_ctor_get(v_a_403_, 5);
v_customCanUnfoldPredicate_x3f_427_ = lean_ctor_get(v_a_403_, 6);
v_univApprox_428_ = lean_ctor_get_uint8(v_a_403_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_429_ = lean_ctor_get_uint8(v_a_403_, sizeof(void*)*7 + 2);
v_cacheInferType_430_ = lean_ctor_get_uint8(v_a_403_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_420_);
v___x_431_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_417_, v_keyedConfig_420_);
lean_inc(v_customCanUnfoldPredicate_x3f_427_);
lean_inc(v_synthPendingDepth_426_);
lean_inc(v_defEqCtx_x3f_425_);
lean_inc_ref(v_localInstances_424_);
lean_inc_ref(v_lctx_423_);
lean_inc(v_zetaDeltaSet_422_);
v___x_432_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_432_, 0, v___x_431_);
lean_ctor_set(v___x_432_, 1, v_zetaDeltaSet_422_);
lean_ctor_set(v___x_432_, 2, v_lctx_423_);
lean_ctor_set(v___x_432_, 3, v_localInstances_424_);
lean_ctor_set(v___x_432_, 4, v_defEqCtx_x3f_425_);
lean_ctor_set(v___x_432_, 5, v_synthPendingDepth_426_);
lean_ctor_set(v___x_432_, 6, v_customCanUnfoldPredicate_x3f_427_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*7, v_trackZetaDelta_421_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*7 + 1, v_univApprox_428_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*7 + 2, v_inTypeClassResolution_429_);
lean_ctor_set_uint8(v___x_432_, sizeof(void*)*7 + 3, v_cacheInferType_430_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(v_type_401_, v___f_416_, v___x_418_, v___x_418_, v___x_432_, v_a_404_, v_a_405_, v_a_406_);
v___x_433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_433_, 0, _res.v0);
}
lean_dec_ref_known(v___x_432_, 7);
v___y_409_ = v___x_433_;
goto v___jp_408_;
}
else
{
lean_object* v___x_434_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__1___redArg(v_type_401_, v___f_416_, v___x_418_, v___x_418_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v___x_434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_434_, 0, _res.v0);
}
v___y_409_ = v___x_434_;
goto v___jp_408_;
}
v___jp_408_:
{
if (lean_ptr_tag(v___y_409_) == 0)
{
lean_object* v_a_410_; uint8_t v_tag_411_; 
v_a_410_ = lean_ctor_get(v___y_409_, 0);
lean_inc(v_a_410_);
lean_dec_ref_known(v___y_409_, 1);
v_tag_411_ = 0;
struct lean_results_1 _res = {v_a_410_, v_tag_411_};
return _res;
}
else
{
lean_object* v_a_412_; uint8_t v_tag_413_; 
v_a_412_ = lean_ctor_get(v___y_409_, 0);
lean_inc(v_a_412_);
lean_dec_ref_known(v___y_409_, 1);
v_tag_413_ = 1;
struct lean_results_1 _res = {v_a_412_, v_tag_413_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___boxed(lean_object* v_type_435_, lean_object* v_k_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v_res_442_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(v_type_435_, v_k_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_);
v_res_442_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_442_, 0, _res.v0);
}
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
lean_dec(v_a_438_);
lean_dec_ref(v_a_437_);
return v_res_442_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs(lean_object* v_00_u03b1_443_, lean_object* v_type_444_, lean_object* v_k_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_){
_start:
{
return l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(v_type_444_, v_k_445_, v_a_446_, v_a_447_, v_a_448_, v_a_449_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___boxed(lean_object* v_00_u03b1_453_, lean_object* v_type_454_, lean_object* v_k_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs(v_00_u03b1_453_, v_type_454_, v_k_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
v_res_461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_461_, 0, _res.v0);
}
lean_dec(v_a_459_);
lean_dec_ref(v_a_458_);
lean_dec(v_a_457_);
lean_dec_ref(v_a_456_);
return v_res_461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0(lean_object* v_00_u03b1_462_, lean_object* v_msg_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v_msg_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___boxed(lean_object* v_00_u03b1_471_, lean_object* v_msg_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
lean_object* v_res_478_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0(v_00_u03b1_471_, v_msg_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
v_res_478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_478_, 0, _res.v0);
}
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
return v_res_478_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_479_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0);
v___x_480_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg(){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___closed__0);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg___boxed(lean_object* v___dummy_483_){
_start:
{
lean_object* v_res_484_; 
v_res_484_ = l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg();
return v_res_484_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0(void){
_start:
{
lean_object* v___x_485_; 
v___x_485_ = l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___redArg();
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3(lean_object* v_00_u03b2_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0);
return v___x_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0(lean_object* v___y_488_, uint8_t v_isExporting_489_, lean_object* v___x_490_, lean_object* v___y_491_, lean_object* v___x_492_, lean_object* v_a_x3f_493_){
_start:
{
lean_object* v___x_495_; lean_object* v_env_496_; lean_object* v_nextMacroScope_497_; lean_object* v_ngen_498_; lean_object* v_auxDeclNGen_499_; lean_object* v_traceState_500_; lean_object* v_recordedDeps_501_; lean_object* v_messages_502_; lean_object* v_infoState_503_; lean_object* v_snapshotTasks_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_529_; 
v___x_495_ = lean_st_ref_take(v___y_488_);
v_env_496_ = lean_ctor_get(v___x_495_, 0);
v_nextMacroScope_497_ = lean_ctor_get(v___x_495_, 1);
v_ngen_498_ = lean_ctor_get(v___x_495_, 2);
v_auxDeclNGen_499_ = lean_ctor_get(v___x_495_, 3);
v_traceState_500_ = lean_ctor_get(v___x_495_, 4);
v_recordedDeps_501_ = lean_ctor_get(v___x_495_, 6);
v_messages_502_ = lean_ctor_get(v___x_495_, 7);
v_infoState_503_ = lean_ctor_get(v___x_495_, 8);
v_snapshotTasks_504_ = lean_ctor_get(v___x_495_, 9);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_529_ == 0)
{
lean_object* v_unused_530_; 
v_unused_530_ = lean_ctor_get(v___x_495_, 5);
lean_dec(v_unused_530_);
v___x_506_ = v___x_495_;
v_isShared_507_ = v_isSharedCheck_529_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_snapshotTasks_504_);
lean_inc(v_infoState_503_);
lean_inc(v_messages_502_);
lean_inc(v_recordedDeps_501_);
lean_inc(v_traceState_500_);
lean_inc(v_auxDeclNGen_499_);
lean_inc(v_ngen_498_);
lean_inc(v_nextMacroScope_497_);
lean_inc(v_env_496_);
lean_dec(v___x_495_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_529_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_508_; lean_object* v___x_510_; 
v___x_508_ = l_Lean_Environment_setExporting(v_env_496_, v_isExporting_489_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 5, v___x_490_);
lean_ctor_set(v___x_506_, 0, v___x_508_);
v___x_510_ = v___x_506_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_528_, 1, v_nextMacroScope_497_);
lean_ctor_set(v_reuseFailAlloc_528_, 2, v_ngen_498_);
lean_ctor_set(v_reuseFailAlloc_528_, 3, v_auxDeclNGen_499_);
lean_ctor_set(v_reuseFailAlloc_528_, 4, v_traceState_500_);
lean_ctor_set(v_reuseFailAlloc_528_, 5, v___x_490_);
lean_ctor_set(v_reuseFailAlloc_528_, 6, v_recordedDeps_501_);
lean_ctor_set(v_reuseFailAlloc_528_, 7, v_messages_502_);
lean_ctor_set(v_reuseFailAlloc_528_, 8, v_infoState_503_);
lean_ctor_set(v_reuseFailAlloc_528_, 9, v_snapshotTasks_504_);
v___x_510_ = v_reuseFailAlloc_528_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_mctx_513_; lean_object* v_zetaDeltaFVarIds_514_; lean_object* v_postponed_515_; lean_object* v_diag_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_526_; 
v___x_511_ = lean_st_ref_put(v___y_488_, v___x_510_);
v___x_512_ = lean_st_ref_take(v___y_491_);
v_mctx_513_ = lean_ctor_get(v___x_512_, 0);
v_zetaDeltaFVarIds_514_ = lean_ctor_get(v___x_512_, 2);
v_postponed_515_ = lean_ctor_get(v___x_512_, 3);
v_diag_516_ = lean_ctor_get(v___x_512_, 4);
v_isSharedCheck_526_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_526_ == 0)
{
lean_object* v_unused_527_; 
v_unused_527_ = lean_ctor_get(v___x_512_, 1);
lean_dec(v_unused_527_);
v___x_518_ = v___x_512_;
v_isShared_519_ = v_isSharedCheck_526_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_diag_516_);
lean_inc(v_postponed_515_);
lean_inc(v_zetaDeltaFVarIds_514_);
lean_inc(v_mctx_513_);
lean_dec(v___x_512_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_526_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v___x_522_; 
v___x_520_ = lean_box(0);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 1, v___x_492_);
v___x_522_ = v___x_518_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v_mctx_513_);
lean_ctor_set(v_reuseFailAlloc_525_, 1, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_525_, 2, v_zetaDeltaFVarIds_514_);
lean_ctor_set(v_reuseFailAlloc_525_, 3, v_postponed_515_);
lean_ctor_set(v_reuseFailAlloc_525_, 4, v_diag_516_);
v___x_522_ = v_reuseFailAlloc_525_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
lean_object* v___x_523_; uint8_t v_tag_524_; 
v___x_523_ = lean_st_ref_put(v___y_491_, v___x_522_);
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_524_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v___y_531_, lean_object* v_isExporting_532_, lean_object* v___x_533_, lean_object* v___y_534_, lean_object* v___x_535_, lean_object* v_a_x3f_536_, lean_object* v___y_537_){
_start:
{
uint8_t v_isExporting_boxed_538_; lean_object* v_res_539_; 
v_isExporting_boxed_538_ = lean_unbox(v_isExporting_532_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0(v___y_531_, v_isExporting_boxed_538_, v___x_533_, v___y_534_, v___x_535_, v_a_x3f_536_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v_a_x3f_536_);
lean_dec(v___y_534_);
lean_dec(v___y_531_);
return v_res_539_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; 
v___x_540_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0);
v___x_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg(){
_start:
{
lean_object* v___x_543_; 
v___x_543_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___closed__0);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg___boxed(lean_object* v___dummy_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg();
return v_res_545_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_546_; 
v___x_546_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4___redArg();
return v___x_546_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1);
v___x_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
lean_ctor_set(v___x_548_, 1, v___x_547_);
return v___x_548_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_549_ = lean_unsigned_to_nat(0u);
v___x_550_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1);
v___x_551_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_551_, 0, v___x_550_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
lean_ctor_set(v___x_551_, 2, v___x_549_);
return v___x_551_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_552_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0);
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v___x_552_);
lean_ctor_set(v___x_553_, 1, v___x_552_);
return v___x_553_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; 
v___x_554_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0);
v___x_555_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3);
v___x_556_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__2);
v___x_557_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__1);
v___x_558_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__1);
v___x_559_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0);
v___x_560_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v___x_558_);
lean_ctor_set(v___x_560_, 2, v___x_557_);
lean_ctor_set(v___x_560_, 3, v___x_558_);
lean_ctor_set(v___x_560_, 4, v___x_558_);
lean_ctor_set(v___x_560_, 5, v___x_558_);
lean_ctor_set(v___x_560_, 6, v___x_556_);
lean_ctor_set(v___x_560_, 7, v___x_555_);
lean_ctor_set(v___x_560_, 8, v___x_554_);
return v___x_560_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg(lean_object* v_x_561_, uint8_t v_isExporting_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v___x_568_; lean_object* v_env_569_; lean_object* v___x_570_; uint8_t v_isModule_571_; 
v___x_568_ = lean_st_ref_get(v___y_566_);
v_env_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc_ref(v_env_569_);
lean_dec(v___x_568_);
v___x_570_ = l_Lean_Environment_header(v_env_569_);
v_isModule_571_ = lean_ctor_get_uint8(v___x_570_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_570_);
if (v_isModule_571_ == 0)
{
lean_object* v___x_572_; 
lean_dec_ref(v_env_569_);
lean_inc(v___y_566_);
lean_inc_ref(v___y_565_);
lean_inc(v___y_564_);
lean_inc_ref(v___y_563_);
v___x_572_ = lean_apply_5(v_x_561_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_572_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_572_);
lean_dec_ref(v___x_572_);
return _res;
}
else
{
uint8_t v_isExporting_573_; 
v_isExporting_573_ = lean_ctor_get_uint8(v_env_569_, sizeof(void*)*13);
lean_dec_ref(v_env_569_);
if (v_isExporting_562_ == 0)
{
if (v_isExporting_573_ == 0)
{
lean_object* v___x_628_; 
lean_inc(v___y_566_);
lean_inc_ref(v___y_565_);
lean_inc(v___y_564_);
lean_inc_ref(v___y_563_);
v___x_628_ = lean_apply_5(v_x_561_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_628_);
lean_dec_ref(v___x_628_);
return _res;
}
else
{
goto v___jp_574_;
}
}
else
{
if (v_isExporting_573_ == 0)
{
goto v___jp_574_;
}
else
{
lean_object* v___x_629_; 
lean_inc(v___y_566_);
lean_inc_ref(v___y_565_);
lean_inc(v___y_564_);
lean_inc_ref(v___y_563_);
v___x_629_ = lean_apply_5(v_x_561_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_629_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_629_);
lean_dec_ref(v___x_629_);
return _res;
}
}
v___jp_574_:
{
lean_object* v___x_575_; lean_object* v_env_576_; lean_object* v_nextMacroScope_577_; lean_object* v_ngen_578_; lean_object* v_auxDeclNGen_579_; lean_object* v_traceState_580_; lean_object* v_recordedDeps_581_; lean_object* v_messages_582_; lean_object* v_infoState_583_; lean_object* v_snapshotTasks_584_; lean_object* v___x_586_; uint8_t v_isShared_587_; uint8_t v_isSharedCheck_626_; 
v___x_575_ = lean_st_ref_take(v___y_566_);
v_env_576_ = lean_ctor_get(v___x_575_, 0);
v_nextMacroScope_577_ = lean_ctor_get(v___x_575_, 1);
v_ngen_578_ = lean_ctor_get(v___x_575_, 2);
v_auxDeclNGen_579_ = lean_ctor_get(v___x_575_, 3);
v_traceState_580_ = lean_ctor_get(v___x_575_, 4);
v_recordedDeps_581_ = lean_ctor_get(v___x_575_, 6);
v_messages_582_ = lean_ctor_get(v___x_575_, 7);
v_infoState_583_ = lean_ctor_get(v___x_575_, 8);
v_snapshotTasks_584_ = lean_ctor_get(v___x_575_, 9);
v_isSharedCheck_626_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_626_ == 0)
{
lean_object* v_unused_627_; 
v_unused_627_ = lean_ctor_get(v___x_575_, 5);
lean_dec(v_unused_627_);
v___x_586_ = v___x_575_;
v_isShared_587_ = v_isSharedCheck_626_;
goto v_resetjp_585_;
}
else
{
lean_inc(v_snapshotTasks_584_);
lean_inc(v_infoState_583_);
lean_inc(v_messages_582_);
lean_inc(v_recordedDeps_581_);
lean_inc(v_traceState_580_);
lean_inc(v_auxDeclNGen_579_);
lean_inc(v_ngen_578_);
lean_inc(v_nextMacroScope_577_);
lean_inc(v_env_576_);
lean_dec(v___x_575_);
v___x_586_ = lean_box(0);
v_isShared_587_ = v_isSharedCheck_626_;
goto v_resetjp_585_;
}
v_resetjp_585_:
{
lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_591_; 
v___x_588_ = l_Lean_Environment_setExporting(v_env_576_, v_isExporting_562_);
v___x_589_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
if (v_isShared_587_ == 0)
{
lean_ctor_set(v___x_586_, 5, v___x_589_);
lean_ctor_set(v___x_586_, 0, v___x_588_);
v___x_591_ = v___x_586_;
goto v_reusejp_590_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v___x_588_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_nextMacroScope_577_);
lean_ctor_set(v_reuseFailAlloc_625_, 2, v_ngen_578_);
lean_ctor_set(v_reuseFailAlloc_625_, 3, v_auxDeclNGen_579_);
lean_ctor_set(v_reuseFailAlloc_625_, 4, v_traceState_580_);
lean_ctor_set(v_reuseFailAlloc_625_, 5, v___x_589_);
lean_ctor_set(v_reuseFailAlloc_625_, 6, v_recordedDeps_581_);
lean_ctor_set(v_reuseFailAlloc_625_, 7, v_messages_582_);
lean_ctor_set(v_reuseFailAlloc_625_, 8, v_infoState_583_);
lean_ctor_set(v_reuseFailAlloc_625_, 9, v_snapshotTasks_584_);
v___x_591_ = v_reuseFailAlloc_625_;
goto v_reusejp_590_;
}
v_reusejp_590_:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v_mctx_594_; lean_object* v_zetaDeltaFVarIds_595_; lean_object* v_postponed_596_; lean_object* v_diag_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_623_; 
v___x_592_ = lean_st_ref_put(v___y_566_, v___x_591_);
v___x_593_ = lean_st_ref_take(v___y_564_);
v_mctx_594_ = lean_ctor_get(v___x_593_, 0);
v_zetaDeltaFVarIds_595_ = lean_ctor_get(v___x_593_, 2);
v_postponed_596_ = lean_ctor_get(v___x_593_, 3);
v_diag_597_ = lean_ctor_get(v___x_593_, 4);
v_isSharedCheck_623_ = !lean_is_exclusive(v___x_593_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; 
v_unused_624_ = lean_ctor_get(v___x_593_, 1);
lean_dec(v_unused_624_);
v___x_599_ = v___x_593_;
v_isShared_600_ = v_isSharedCheck_623_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_diag_597_);
lean_inc(v_postponed_596_);
lean_inc(v_zetaDeltaFVarIds_595_);
lean_inc(v_mctx_594_);
lean_dec(v___x_593_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_623_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; lean_object* v___x_603_; 
v___x_601_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v___x_601_);
v___x_603_ = v___x_599_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_mctx_594_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_622_, 2, v_zetaDeltaFVarIds_595_);
lean_ctor_set(v_reuseFailAlloc_622_, 3, v_postponed_596_);
lean_ctor_set(v_reuseFailAlloc_622_, 4, v_diag_597_);
v___x_603_ = v_reuseFailAlloc_622_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; lean_object* v_r_605_; 
v___x_604_ = lean_st_ref_put(v___y_564_, v___x_603_);
lean_inc(v___y_566_);
lean_inc_ref(v___y_565_);
lean_inc(v___y_564_);
lean_inc_ref(v___y_563_);
v_r_605_ = lean_apply_5(v_x_561_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, lean_box(0));
if (lean_ptr_tag(v_r_605_) == 0)
{
lean_object* v_a_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_616_; 
v_a_606_ = lean_ctor_get(v_r_605_, 0);
v_isSharedCheck_616_ = !lean_is_exclusive(v_r_605_);
if (v_isSharedCheck_616_ == 0)
{
v___x_608_ = v_r_605_;
v_isShared_609_ = v_isSharedCheck_616_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_a_606_);
lean_dec(v_r_605_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_616_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
lean_object* v___x_611_; 
lean_inc(v_a_606_);
if (v_isShared_609_ == 0)
{
lean_ctor_set_tag(v___x_608_, 1);
v___x_611_ = v___x_608_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_615_; 
v_reuseFailAlloc_615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_615_, 0, v_a_606_);
v___x_611_ = v_reuseFailAlloc_615_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
lean_object* v___y_612_; uint8_t v___y_613_; uint8_t v_tag_614_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0(v___y_566_, v_isExporting_573_, v___x_589_, v___y_564_, v___x_601_, v___x_611_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
lean_dec_ref(v___x_611_);
lean_dec(v___y_612_);
v_tag_614_ = 0;
struct lean_results_1 _res = {v_a_606_, v_tag_614_};
return _res;
}
}
}
else
{
lean_object* v_a_617_; lean_object* v___x_618_; lean_object* v___y_619_; uint8_t v___y_620_; uint8_t v_tag_621_; 
v_a_617_ = lean_ctor_get(v_r_605_, 0);
lean_inc(v_a_617_);
lean_dec_ref_known(v_r_605_, 1);
v___x_618_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___lam__0(v___y_566_, v_isExporting_573_, v___x_589_, v___y_564_, v___x_601_, v___x_618_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
lean_dec(v___y_619_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v_a_617_, v_tag_621_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___boxed(lean_object* v_x_630_, lean_object* v_isExporting_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
uint8_t v_isExporting_boxed_637_; lean_object* v_res_638_; 
v_isExporting_boxed_637_ = lean_unbox(v_isExporting_631_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg(v_x_630_, v_isExporting_boxed_637_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(lean_object* v_x_639_, uint8_t v_when_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
if (v_when_640_ == 0)
{
lean_object* v___x_646_; 
lean_inc(v___y_644_);
lean_inc_ref(v___y_643_);
lean_inc(v___y_642_);
lean_inc_ref(v___y_641_);
v___x_646_ = lean_apply_5(v_x_639_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_646_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_646_);
lean_dec_ref(v___x_646_);
return _res;
}
else
{
uint8_t v___x_647_; 
v___x_647_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg(v_x_639_, v___x_647_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg___boxed(lean_object* v_x_650_, lean_object* v_when_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
uint8_t v_when_boxed_657_; lean_object* v_res_658_; 
v_when_boxed_657_ = lean_unbox(v_when_651_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(v_x_650_, v_when_boxed_657_, v___y_652_, v___y_653_, v___y_654_, v___y_655_);
v_res_658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_658_, 0, _res.v0);
}
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
return v_res_658_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___lam__0___closed__1(void){
_start:
{
lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_660_ = ((lean_object*)(l_Lean_validateDefEqAttr___lam__0___closed__0));
v___x_661_ = l_Lean_stringToMessageData(v___x_660_);
return v___x_661_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___lam__0___closed__3(void){
_start:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = ((lean_object*)(l_Lean_validateDefEqAttr___lam__0___closed__2));
v___x_664_ = l_Lean_stringToMessageData(v___x_663_);
return v___x_664_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___lam__0___closed__5(void){
_start:
{
lean_object* v___x_666_; lean_object* v___x_667_; 
v___x_666_ = ((lean_object*)(l_Lean_validateDefEqAttr___lam__0___closed__4));
v___x_667_ = l_Lean_stringToMessageData(v___x_666_);
return v___x_667_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___lam__0___closed__6(void){
_start:
{
lean_object* v___x_668_; lean_object* v___x_669_; 
v___x_668_ = lean_obj_once(&l_Lean_validateDefEqAttr___lam__0___closed__5, &l_Lean_validateDefEqAttr___lam__0___closed__5_once, _init_l_Lean_validateDefEqAttr___lam__0___closed__5);
v___x_669_ = l_Lean_MessageData_note(v___x_668_);
return v___x_669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr___lam__0(lean_object* v___x_670_, lean_object* v_lhs_671_, lean_object* v_rhs_672_, uint8_t v___x_673_, uint8_t v_a_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_){
_start:
{
lean_object* v_toCold_680_; uint8_t v_trackZetaDelta_681_; lean_object* v_zetaDeltaSet_682_; lean_object* v_lctx_683_; lean_object* v_localInstances_684_; lean_object* v_defEqCtx_x3f_685_; lean_object* v_synthPendingDepth_686_; lean_object* v_customCanUnfoldPredicate_x3f_687_; uint8_t v_univApprox_688_; uint8_t v_inTypeClassResolution_689_; uint8_t v_cacheInferType_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_814_; 
v_toCold_680_ = lean_ctor_get(v___y_677_, 0);
lean_inc_ref(v_toCold_680_);
v_trackZetaDelta_681_ = lean_ctor_get_uint8(v___y_675_, sizeof(void*)*7);
v_zetaDeltaSet_682_ = lean_ctor_get(v___y_675_, 1);
v_lctx_683_ = lean_ctor_get(v___y_675_, 2);
v_localInstances_684_ = lean_ctor_get(v___y_675_, 3);
v_defEqCtx_x3f_685_ = lean_ctor_get(v___y_675_, 4);
v_synthPendingDepth_686_ = lean_ctor_get(v___y_675_, 5);
v_customCanUnfoldPredicate_x3f_687_ = lean_ctor_get(v___y_675_, 6);
v_univApprox_688_ = lean_ctor_get_uint8(v___y_675_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_689_ = lean_ctor_get_uint8(v___y_675_, sizeof(void*)*7 + 2);
v_cacheInferType_690_ = lean_ctor_get_uint8(v___y_675_, sizeof(void*)*7 + 3);
v_isSharedCheck_814_ = !lean_is_exclusive(v___y_675_);
if (v_isSharedCheck_814_ == 0)
{
lean_object* v_unused_815_; 
v_unused_815_ = lean_ctor_get(v___y_675_, 0);
lean_dec(v_unused_815_);
v___x_692_ = v___y_675_;
v_isShared_693_ = v_isSharedCheck_814_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_687_);
lean_inc(v_synthPendingDepth_686_);
lean_inc(v_defEqCtx_x3f_685_);
lean_inc(v_localInstances_684_);
lean_inc(v_lctx_683_);
lean_inc(v_zetaDeltaSet_682_);
lean_dec(v___y_675_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_814_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v_currRecDepth_694_; lean_object* v_ref_695_; uint8_t v_suppressElabErrors_696_; uint8_t v_checkDeprecated_697_; uint8_t v_isRecordingDeps_698_; lean_object* v_fileName_699_; lean_object* v_fileMap_700_; lean_object* v_options_701_; lean_object* v_currNamespace_702_; lean_object* v_openDecls_703_; lean_object* v_initHeartbeats_704_; lean_object* v_maxHeartbeats_705_; lean_object* v_quotContext_706_; lean_object* v_currMacroScope_707_; lean_object* v_cancelTk_x3f_708_; lean_object* v_inheritedTraceOptions_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_812_; 
v_currRecDepth_694_ = lean_ctor_get(v___y_677_, 1);
v_ref_695_ = lean_ctor_get(v___y_677_, 2);
v_suppressElabErrors_696_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*3 + 2);
v_checkDeprecated_697_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*3 + 3);
v_isRecordingDeps_698_ = lean_ctor_get_uint8(v___y_677_, sizeof(void*)*3 + 4);
v_fileName_699_ = lean_ctor_get(v_toCold_680_, 0);
v_fileMap_700_ = lean_ctor_get(v_toCold_680_, 1);
v_options_701_ = lean_ctor_get(v_toCold_680_, 2);
v_currNamespace_702_ = lean_ctor_get(v_toCold_680_, 4);
v_openDecls_703_ = lean_ctor_get(v_toCold_680_, 5);
v_initHeartbeats_704_ = lean_ctor_get(v_toCold_680_, 6);
v_maxHeartbeats_705_ = lean_ctor_get(v_toCold_680_, 7);
v_quotContext_706_ = lean_ctor_get(v_toCold_680_, 8);
v_currMacroScope_707_ = lean_ctor_get(v_toCold_680_, 9);
v_cancelTk_x3f_708_ = lean_ctor_get(v_toCold_680_, 10);
v_inheritedTraceOptions_709_ = lean_ctor_get(v_toCold_680_, 11);
v_isSharedCheck_812_ = !lean_is_exclusive(v_toCold_680_);
if (v_isSharedCheck_812_ == 0)
{
lean_object* v_unused_813_; 
v_unused_813_ = lean_ctor_get(v_toCold_680_, 3);
lean_dec(v_unused_813_);
v___x_711_ = v_toCold_680_;
v_isShared_712_ = v_isSharedCheck_812_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_inheritedTraceOptions_709_);
lean_inc(v_cancelTk_x3f_708_);
lean_inc(v_currMacroScope_707_);
lean_inc(v_quotContext_706_);
lean_inc(v_maxHeartbeats_705_);
lean_inc(v_initHeartbeats_704_);
lean_inc(v_openDecls_703_);
lean_inc(v_currNamespace_702_);
lean_inc(v_options_701_);
lean_inc(v_fileMap_700_);
lean_inc(v_fileName_699_);
lean_dec(v_toCold_680_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_812_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
uint64_t v___x_713_; lean_object* v___x_714_; lean_object* v___x_716_; 
v___x_713_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_670_);
v___x_714_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_714_, 0, v___x_670_);
lean_ctor_set_uint64(v___x_714_, sizeof(void*)*1, v___x_713_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 0, v___x_714_);
v___x_716_ = v___x_692_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_811_; 
v_reuseFailAlloc_811_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_811_, 0, v___x_714_);
lean_ctor_set(v_reuseFailAlloc_811_, 1, v_zetaDeltaSet_682_);
lean_ctor_set(v_reuseFailAlloc_811_, 2, v_lctx_683_);
lean_ctor_set(v_reuseFailAlloc_811_, 3, v_localInstances_684_);
lean_ctor_set(v_reuseFailAlloc_811_, 4, v_defEqCtx_x3f_685_);
lean_ctor_set(v_reuseFailAlloc_811_, 5, v_synthPendingDepth_686_);
lean_ctor_set(v_reuseFailAlloc_811_, 6, v_customCanUnfoldPredicate_x3f_687_);
lean_ctor_set_uint8(v_reuseFailAlloc_811_, sizeof(void*)*7, v_trackZetaDelta_681_);
lean_ctor_set_uint8(v_reuseFailAlloc_811_, sizeof(void*)*7 + 1, v_univApprox_688_);
lean_ctor_set_uint8(v_reuseFailAlloc_811_, sizeof(void*)*7 + 2, v_inTypeClassResolution_689_);
lean_ctor_set_uint8(v_reuseFailAlloc_811_, sizeof(void*)*7 + 3, v_cacheInferType_690_);
v___x_716_ = v_reuseFailAlloc_811_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___y_718_; uint16_t v___y_719_; lean_object* v_fileName_720_; lean_object* v_fileMap_721_; lean_object* v_currNamespace_722_; lean_object* v_openDecls_723_; lean_object* v_initHeartbeats_724_; lean_object* v_maxHeartbeats_725_; lean_object* v_quotContext_726_; lean_object* v_currMacroScope_727_; lean_object* v_cancelTk_x3f_728_; lean_object* v_inheritedTraceOptions_729_; lean_object* v_currRecDepth_730_; lean_object* v_ref_731_; uint8_t v_suppressElabErrors_732_; uint8_t v_checkDeprecated_733_; uint8_t v_isRecordingDeps_734_; lean_object* v___y_735_; uint8_t v___y_774_; lean_object* v___y_775_; uint16_t v___y_776_; lean_object* v___y_799_; 
if (v_isRecordingDeps_698_ == 0)
{
lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_808_ = l_Lean_Meta_smartUnfolding;
v___x_809_ = l_Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1(v_options_701_, v___x_808_, v_a_674_);
v___y_799_ = v___x_809_;
goto v___jp_798_;
}
else
{
lean_object* v___x_810_; 
v___x_810_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_701_);
v___y_799_ = v___x_810_;
goto v___jp_798_;
}
v___jp_717_:
{
lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_739_; 
v___x_736_ = l_Lean_maxRecDepth;
v___x_737_ = l_Lean_Option_get___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__0(v___y_718_, v___x_736_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 11, v_inheritedTraceOptions_729_);
lean_ctor_set(v___x_711_, 10, v_cancelTk_x3f_728_);
lean_ctor_set(v___x_711_, 9, v_currMacroScope_727_);
lean_ctor_set(v___x_711_, 8, v_quotContext_726_);
lean_ctor_set(v___x_711_, 7, v_maxHeartbeats_725_);
lean_ctor_set(v___x_711_, 6, v_initHeartbeats_724_);
lean_ctor_set(v___x_711_, 5, v_openDecls_723_);
lean_ctor_set(v___x_711_, 4, v_currNamespace_722_);
lean_ctor_set(v___x_711_, 3, v___x_737_);
lean_ctor_set(v___x_711_, 2, v___y_718_);
lean_ctor_set(v___x_711_, 1, v_fileMap_721_);
lean_ctor_set(v___x_711_, 0, v_fileName_720_);
v___x_739_ = v___x_711_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_fileName_720_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v_fileMap_721_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v___y_718_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v___x_737_);
lean_ctor_set(v_reuseFailAlloc_772_, 4, v_currNamespace_722_);
lean_ctor_set(v_reuseFailAlloc_772_, 5, v_openDecls_723_);
lean_ctor_set(v_reuseFailAlloc_772_, 6, v_initHeartbeats_724_);
lean_ctor_set(v_reuseFailAlloc_772_, 7, v_maxHeartbeats_725_);
lean_ctor_set(v_reuseFailAlloc_772_, 8, v_quotContext_726_);
lean_ctor_set(v_reuseFailAlloc_772_, 9, v_currMacroScope_727_);
lean_ctor_set(v_reuseFailAlloc_772_, 10, v_cancelTk_x3f_728_);
lean_ctor_set(v_reuseFailAlloc_772_, 11, v_inheritedTraceOptions_729_);
v___x_739_ = v_reuseFailAlloc_772_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
lean_object* v___x_740_; lean_object* v___y_741_; uint8_t v___y_742_; 
v___x_740_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_740_, 0, v___x_739_);
lean_ctor_set(v___x_740_, 1, v_currRecDepth_730_);
lean_ctor_set(v___x_740_, 2, v_ref_731_);
lean_ctor_set_uint16(v___x_740_, sizeof(void*)*3, v___y_719_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 2, v_suppressElabErrors_732_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 3, v_checkDeprecated_733_);
lean_ctor_set_uint8(v___x_740_, sizeof(void*)*3 + 4, v_isRecordingDeps_734_);
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_lhs_671_, v_rhs_672_, v___x_716_, v___y_676_, v___x_740_, v___y_735_);
v___y_741_ = _res.v0;
v___y_742_ = _res.v1;
}
lean_dec_ref_known(v___x_740_, 3);
if (v___y_742_ == 0)
{
lean_object* v_fst_743_; lean_object* v_snd_744_; lean_object* v___x_746_; uint8_t v_isShared_747_; uint8_t v_isSharedCheck_770_; 
v_fst_743_ = lean_ctor_get(v___y_741_, 0);
v_snd_744_ = lean_ctor_get(v___y_741_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v___y_741_);
if (v_isSharedCheck_770_ == 0)
{
v___x_746_ = v___y_741_;
v_isShared_747_ = v_isSharedCheck_770_;
goto v_resetjp_745_;
}
else
{
lean_inc(v_snd_744_);
lean_inc(v_fst_743_);
lean_dec(v___y_741_);
v___x_746_ = lean_box(0);
v_isShared_747_ = v_isSharedCheck_770_;
goto v_resetjp_745_;
}
v_resetjp_745_:
{
lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_751_; 
v___x_748_ = lean_obj_once(&l_Lean_validateDefEqAttr___lam__0___closed__1, &l_Lean_validateDefEqAttr___lam__0___closed__1_once, _init_l_Lean_validateDefEqAttr___lam__0___closed__1);
lean_inc(v_fst_743_);
v___x_749_ = l_Lean_indentExpr(v_fst_743_);
if (v_isShared_747_ == 0)
{
lean_ctor_set_tag(v___x_746_, 8);
lean_ctor_set(v___x_746_, 1, v___x_749_);
lean_ctor_set(v___x_746_, 0, v___x_748_);
v___x_751_ = v___x_746_;
goto v_reusejp_750_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v___x_748_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v___x_749_);
v___x_751_ = v_reuseFailAlloc_769_;
goto v_reusejp_750_;
}
v_reusejp_750_:
{
lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v_env_757_; uint8_t v_isExporting_758_; 
v___x_752_ = lean_obj_once(&l_Lean_validateDefEqAttr___lam__0___closed__3, &l_Lean_validateDefEqAttr___lam__0___closed__3_once, _init_l_Lean_validateDefEqAttr___lam__0___closed__3);
v___x_753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_751_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
lean_inc(v_snd_744_);
v___x_754_ = l_Lean_indentExpr(v_snd_744_);
v___x_755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_753_);
lean_ctor_set(v___x_755_, 1, v___x_754_);
v___x_756_ = lean_st_ref_get(v___y_678_);
v_env_757_ = lean_ctor_get(v___x_756_, 0);
lean_inc_ref(v_env_757_);
lean_dec(v___x_756_);
v_isExporting_758_ = lean_ctor_get_uint8(v_env_757_, sizeof(void*)*13);
lean_dec_ref(v_env_757_);
if (v_isExporting_758_ == 0)
{
uint8_t v_tag_759_; 
lean_dec(v_snd_744_);
lean_dec(v_fst_743_);
lean_dec_ref(v___x_716_);
lean_dec_ref(v___y_677_);
v_tag_759_ = 0;
struct lean_results_1 _res = {v___x_755_, v_tag_759_};
return _res;
}
else
{
lean_object* v___x_760_; lean_object* v___y_761_; uint8_t v___y_762_; 
v___x_760_ = lean_alloc_closure((void*)(l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___boxed), 7, 2);
lean_closure_set(v___x_760_, 0, v_fst_743_);
lean_closure_set(v___x_760_, 1, v_snd_744_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(v___x_760_, v___x_673_, v___x_716_, v___y_676_, v___y_677_, v___y_678_);
v___y_761_ = _res.v0;
v___y_762_ = _res.v1;
}
lean_dec_ref(v___y_677_);
lean_dec_ref(v___x_716_);
if (v___y_762_ == 0)
{
uint8_t v___x_763_; 
v___x_763_ = lean_unbox(v___y_761_);
lean_dec(v___y_761_);
if (v___x_763_ == 0)
{
uint8_t v_tag_764_; 
v_tag_764_ = 0;
struct lean_results_1 _res = {v___x_755_, v_tag_764_};
return _res;
}
else
{
lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v_tag_767_; 
v___x_765_ = lean_obj_once(&l_Lean_validateDefEqAttr___lam__0___closed__6, &l_Lean_validateDefEqAttr___lam__0___closed__6_once, _init_l_Lean_validateDefEqAttr___lam__0___closed__6);
v___x_766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_766_, 0, v___x_755_);
lean_ctor_set(v___x_766_, 1, v___x_765_);
v_tag_767_ = 0;
struct lean_results_1 _res = {v___x_766_, v_tag_767_};
return _res;
}
}
else
{
uint8_t v_tag_768_; 
lean_dec_ref_known(v___x_755_, 2);
v_tag_768_ = 1;
struct lean_results_1 _res = {v___y_761_, v_tag_768_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_771_; 
lean_dec_ref(v___x_716_);
lean_dec_ref(v___y_677_);
v_tag_771_ = 1;
struct lean_results_1 _res = {v___y_741_, v_tag_771_};
return _res;
}
}
}
v___jp_773_:
{
lean_object* v___x_777_; lean_object* v_env_778_; lean_object* v_nextMacroScope_779_; lean_object* v_ngen_780_; lean_object* v_auxDeclNGen_781_; lean_object* v_traceState_782_; lean_object* v_recordedDeps_783_; lean_object* v_messages_784_; lean_object* v_infoState_785_; lean_object* v_snapshotTasks_786_; lean_object* v___x_788_; uint8_t v_isShared_789_; uint8_t v_isSharedCheck_796_; 
v___x_777_ = lean_st_ref_take(v___y_678_);
v_env_778_ = lean_ctor_get(v___x_777_, 0);
v_nextMacroScope_779_ = lean_ctor_get(v___x_777_, 1);
v_ngen_780_ = lean_ctor_get(v___x_777_, 2);
v_auxDeclNGen_781_ = lean_ctor_get(v___x_777_, 3);
v_traceState_782_ = lean_ctor_get(v___x_777_, 4);
v_recordedDeps_783_ = lean_ctor_get(v___x_777_, 6);
v_messages_784_ = lean_ctor_get(v___x_777_, 7);
v_infoState_785_ = lean_ctor_get(v___x_777_, 8);
v_snapshotTasks_786_ = lean_ctor_get(v___x_777_, 9);
v_isSharedCheck_796_ = !lean_is_exclusive(v___x_777_);
if (v_isSharedCheck_796_ == 0)
{
lean_object* v_unused_797_; 
v_unused_797_ = lean_ctor_get(v___x_777_, 5);
lean_dec(v_unused_797_);
v___x_788_ = v___x_777_;
v_isShared_789_ = v_isSharedCheck_796_;
goto v_resetjp_787_;
}
else
{
lean_inc(v_snapshotTasks_786_);
lean_inc(v_infoState_785_);
lean_inc(v_messages_784_);
lean_inc(v_recordedDeps_783_);
lean_inc(v_traceState_782_);
lean_inc(v_auxDeclNGen_781_);
lean_inc(v_ngen_780_);
lean_inc(v_nextMacroScope_779_);
lean_inc(v_env_778_);
lean_dec(v___x_777_);
v___x_788_ = lean_box(0);
v_isShared_789_ = v_isSharedCheck_796_;
goto v_resetjp_787_;
}
v_resetjp_787_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_793_; 
v___x_790_ = l_Lean_Kernel_enableDiag(v_env_778_, v___y_774_);
v___x_791_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
if (v_isShared_789_ == 0)
{
lean_ctor_set(v___x_788_, 5, v___x_791_);
lean_ctor_set(v___x_788_, 0, v___x_790_);
v___x_793_ = v___x_788_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_795_, 1, v_nextMacroScope_779_);
lean_ctor_set(v_reuseFailAlloc_795_, 2, v_ngen_780_);
lean_ctor_set(v_reuseFailAlloc_795_, 3, v_auxDeclNGen_781_);
lean_ctor_set(v_reuseFailAlloc_795_, 4, v_traceState_782_);
lean_ctor_set(v_reuseFailAlloc_795_, 5, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_795_, 6, v_recordedDeps_783_);
lean_ctor_set(v_reuseFailAlloc_795_, 7, v_messages_784_);
lean_ctor_set(v_reuseFailAlloc_795_, 8, v_infoState_785_);
lean_ctor_set(v_reuseFailAlloc_795_, 9, v_snapshotTasks_786_);
v___x_793_ = v_reuseFailAlloc_795_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v___x_794_; 
v___x_794_ = lean_st_ref_put(v___y_678_, v___x_793_);
lean_inc(v_ref_695_);
lean_inc(v_currRecDepth_694_);
v___y_718_ = v___y_775_;
v___y_719_ = v___y_776_;
v_fileName_720_ = v_fileName_699_;
v_fileMap_721_ = v_fileMap_700_;
v_currNamespace_722_ = v_currNamespace_702_;
v_openDecls_723_ = v_openDecls_703_;
v_initHeartbeats_724_ = v_initHeartbeats_704_;
v_maxHeartbeats_725_ = v_maxHeartbeats_705_;
v_quotContext_726_ = v_quotContext_706_;
v_currMacroScope_727_ = v_currMacroScope_707_;
v_cancelTk_x3f_728_ = v_cancelTk_x3f_708_;
v_inheritedTraceOptions_729_ = v_inheritedTraceOptions_709_;
v_currRecDepth_730_ = v_currRecDepth_694_;
v_ref_731_ = v_ref_695_;
v_suppressElabErrors_732_ = v_suppressElabErrors_696_;
v_checkDeprecated_733_ = v_checkDeprecated_697_;
v_isRecordingDeps_734_ = v_isRecordingDeps_698_;
v___y_735_ = v___y_678_;
goto v___jp_717_;
}
}
}
v___jp_798_:
{
uint16_t v___x_800_; lean_object* v___x_801_; lean_object* v_env_802_; uint8_t v___x_803_; uint16_t v___x_804_; uint16_t v___x_805_; uint16_t v___x_806_; uint8_t v___x_807_; 
v___x_800_ = l_Lean_OptionFlags_ofOptions(v___y_799_);
v___x_801_ = lean_st_ref_get(v___y_678_);
v_env_802_ = lean_ctor_get(v___x_801_, 0);
lean_inc_ref(v_env_802_);
lean_dec(v___x_801_);
v___x_803_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_802_);
lean_dec_ref(v_env_802_);
v___x_804_ = 512;
v___x_805_ = lean_uint16_land(v___x_800_, v___x_804_);
v___x_806_ = 0;
v___x_807_ = lean_uint16_dec_eq(v___x_805_, v___x_806_);
if (v___x_807_ == 0)
{
if (v___x_803_ == 0)
{
v___y_774_ = v___x_673_;
v___y_775_ = v___y_799_;
v___y_776_ = v___x_800_;
goto v___jp_773_;
}
else
{
lean_inc(v_ref_695_);
lean_inc(v_currRecDepth_694_);
v___y_718_ = v___y_799_;
v___y_719_ = v___x_800_;
v_fileName_720_ = v_fileName_699_;
v_fileMap_721_ = v_fileMap_700_;
v_currNamespace_722_ = v_currNamespace_702_;
v_openDecls_723_ = v_openDecls_703_;
v_initHeartbeats_724_ = v_initHeartbeats_704_;
v_maxHeartbeats_725_ = v_maxHeartbeats_705_;
v_quotContext_726_ = v_quotContext_706_;
v_currMacroScope_727_ = v_currMacroScope_707_;
v_cancelTk_x3f_728_ = v_cancelTk_x3f_708_;
v_inheritedTraceOptions_729_ = v_inheritedTraceOptions_709_;
v_currRecDepth_730_ = v_currRecDepth_694_;
v_ref_731_ = v_ref_695_;
v_suppressElabErrors_732_ = v_suppressElabErrors_696_;
v_checkDeprecated_733_ = v_checkDeprecated_697_;
v_isRecordingDeps_734_ = v_isRecordingDeps_698_;
v___y_735_ = v___y_678_;
goto v___jp_717_;
}
}
else
{
if (v___x_803_ == 0)
{
lean_inc(v_ref_695_);
lean_inc(v_currRecDepth_694_);
v___y_718_ = v___y_799_;
v___y_719_ = v___x_800_;
v_fileName_720_ = v_fileName_699_;
v_fileMap_721_ = v_fileMap_700_;
v_currNamespace_722_ = v_currNamespace_702_;
v_openDecls_723_ = v_openDecls_703_;
v_initHeartbeats_724_ = v_initHeartbeats_704_;
v_maxHeartbeats_725_ = v_maxHeartbeats_705_;
v_quotContext_726_ = v_quotContext_706_;
v_currMacroScope_727_ = v_currMacroScope_707_;
v_cancelTk_x3f_728_ = v_cancelTk_x3f_708_;
v_inheritedTraceOptions_729_ = v_inheritedTraceOptions_709_;
v_currRecDepth_730_ = v_currRecDepth_694_;
v_ref_731_ = v_ref_695_;
v_suppressElabErrors_732_ = v_suppressElabErrors_696_;
v_checkDeprecated_733_ = v_checkDeprecated_697_;
v_isRecordingDeps_734_ = v_isRecordingDeps_698_;
v___y_735_ = v___y_678_;
goto v___jp_717_;
}
else
{
v___y_774_ = v_a_674_;
v___y_775_ = v___y_799_;
v___y_776_ = v___x_800_;
goto v___jp_773_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___lam__0___boxed(lean_object* v___x_816_, lean_object* v_lhs_817_, lean_object* v_rhs_818_, lean_object* v___x_819_, lean_object* v_a_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_){
_start:
{
uint8_t v___x_8537__boxed_826_; uint8_t v_a_8538__boxed_827_; lean_object* v_res_828_; 
v___x_8537__boxed_826_ = lean_unbox(v___x_819_);
v_a_8538__boxed_827_ = lean_unbox(v_a_820_);
{
struct lean_results_1 _res = l_Lean_validateDefEqAttr___lam__0(v___x_816_, v_lhs_817_, v_rhs_818_, v___x_8537__boxed_826_, v_a_8538__boxed_827_, v___y_821_, v___y_822_, v___y_823_, v___y_824_);
v_res_828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_828_, 0, _res.v0);
}
lean_dec(v___y_824_);
lean_dec(v___y_822_);
return v_res_828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr___lam__1(lean_object* v_lhs_829_, lean_object* v_rhs_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_){
_start:
{
lean_object* v___y_836_; uint8_t v___y_837_; 
lean_inc_ref(v_rhs_830_);
lean_inc_ref(v_lhs_829_);
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful(v_lhs_829_, v_rhs_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v___y_836_ = _res.v0;
v___y_837_ = _res.v1;
}
if (v___y_837_ == 0)
{
uint8_t v___x_838_; 
v___x_838_ = lean_unbox(v___y_836_);
if (v___x_838_ == 0)
{
uint8_t v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___f_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_839_ = 1;
v___x_840_ = l_Lean_Meta_Context_config(v___y_831_);
v___x_841_ = lean_box(v___x_839_);
lean_inc_ref(v_rhs_830_);
lean_inc_ref(v_lhs_829_);
v___f_842_ = lean_alloc_closure((void*)(l_Lean_validateDefEqAttr___lam__0___boxed), 10, 5);
lean_closure_set(v___f_842_, 0, v___x_840_);
lean_closure_set(v___f_842_, 1, v_lhs_829_);
lean_closure_set(v___f_842_, 2, v_rhs_830_);
lean_closure_set(v___f_842_, 3, v___x_841_);
lean_closure_set(v___f_842_, 4, v___y_836_);
v___x_843_ = lean_unsigned_to_nat(2u);
v___x_844_ = lean_mk_empty_array_with_capacity(v___x_843_);
v___x_845_ = lean_array_push(v___x_844_, v_lhs_829_);
v___x_846_ = lean_array_push(v___x_845_, v_rhs_830_);
v___x_847_ = l_Lean_MessageData_ofLazyM(v___f_842_, v___x_846_);
return l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v___x_847_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
}
else
{
lean_object* v___x_850_; uint8_t v_tag_851_; 
lean_dec(v___y_836_);
lean_dec_ref(v_rhs_830_);
lean_dec_ref(v_lhs_829_);
v___x_850_ = lean_box(0);
v_tag_851_ = 0;
struct lean_results_1 _res = {v___x_850_, v_tag_851_};
return _res;
}
}
else
{
uint8_t v_tag_852_; 
lean_dec_ref(v_rhs_830_);
lean_dec_ref(v_lhs_829_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_836_, v_tag_852_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___lam__1___boxed(lean_object* v_lhs_853_, lean_object* v_rhs_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
lean_object* v_res_860_; 
{
struct lean_results_1 _res = l_Lean_validateDefEqAttr___lam__1(v_lhs_853_, v_rhs_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
return v_res_860_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0);
v___x_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_862_, 0, v___x_861_);
return v___x_862_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_863_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_864_ = lean_unsigned_to_nat(0u);
v___x_865_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v___x_864_);
lean_ctor_set(v___x_865_, 2, v___x_864_);
lean_ctor_set(v___x_865_, 3, v___x_864_);
lean_ctor_set(v___x_865_, 4, v___x_863_);
lean_ctor_set(v___x_865_, 5, v___x_863_);
lean_ctor_set(v___x_865_, 6, v___x_863_);
lean_ctor_set(v___x_865_, 7, v___x_863_);
lean_ctor_set(v___x_865_, 8, v___x_863_);
lean_ctor_set(v___x_865_, 9, v___x_863_);
lean_ctor_set(v___x_865_, 10, v___x_863_);
return v___x_865_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_866_ = lean_unsigned_to_nat(32u);
v___x_867_ = lean_mk_empty_array_with_capacity(v___x_866_);
v___x_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_868_, 0, v___x_867_);
return v___x_868_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3(void){
_start:
{
size_t v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_869_ = ((size_t)5ULL);
v___x_870_ = lean_unsigned_to_nat(0u);
v___x_871_ = lean_unsigned_to_nat(32u);
v___x_872_ = lean_mk_empty_array_with_capacity(v___x_871_);
v___x_873_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__2);
v___x_874_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_874_, 0, v___x_873_);
lean_ctor_set(v___x_874_, 1, v___x_872_);
lean_ctor_set(v___x_874_, 2, v___x_870_);
lean_ctor_set(v___x_874_, 3, v___x_870_);
lean_ctor_set_usize(v___x_874_, 4, v___x_869_);
return v___x_874_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4(void){
_start:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_875_ = lean_box(1);
v___x_876_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_877_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_878_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_878_, 0, v___x_877_);
lean_ctor_set(v___x_878_, 1, v___x_876_);
lean_ctor_set(v___x_878_, 2, v___x_875_);
return v___x_878_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__5));
v___x_881_ = l_Lean_stringToMessageData(v___x_880_);
return v___x_881_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__7));
v___x_884_ = l_Lean_stringToMessageData(v___x_883_);
return v___x_884_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10(void){
_start:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__9));
v___x_887_ = l_Lean_stringToMessageData(v___x_886_);
return v___x_887_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; 
v___x_889_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__11));
v___x_890_ = l_Lean_stringToMessageData(v___x_889_);
return v___x_890_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__13));
v___x_893_ = l_Lean_stringToMessageData(v___x_892_);
return v___x_893_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16(void){
_start:
{
lean_object* v___x_895_; lean_object* v___x_896_; 
v___x_895_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__15));
v___x_896_ = l_Lean_stringToMessageData(v___x_895_);
return v___x_896_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; 
v___x_898_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__17));
v___x_899_ = l_Lean_stringToMessageData(v___x_898_);
return v___x_899_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20(void){
_start:
{
lean_object* v___x_901_; lean_object* v___x_902_; 
v___x_901_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__19));
v___x_902_ = l_Lean_stringToMessageData(v___x_901_);
return v___x_902_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22(void){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__21));
v___x_905_ = l_Lean_stringToMessageData(v___x_904_);
return v___x_905_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_907_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__23));
v___x_908_ = l_Lean_stringToMessageData(v___x_907_);
return v___x_908_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; 
v___x_910_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__25));
v___x_911_ = l_Lean_stringToMessageData(v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_912_, lean_object* v_declHint_913_, lean_object* v___y_914_){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v_env_918_; uint8_t v___x_919_; 
v___x_916_ = lean_box(0);
v___x_917_ = lean_st_ref_get(v___y_914_);
v_env_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc_ref(v_env_918_);
lean_dec(v___x_917_);
v___x_919_ = l_Lean_Name_isAnonymous(v_declHint_913_);
if (v___x_919_ == 0)
{
uint8_t v_isExporting_920_; 
v_isExporting_920_ = lean_ctor_get_uint8(v_env_918_, sizeof(void*)*13);
if (v_isExporting_920_ == 0)
{
uint8_t v_tag_921_; 
lean_dec_ref(v_env_918_);
lean_dec(v_declHint_913_);
v_tag_921_ = 0;
struct lean_results_1 _res = {v_msg_912_, v_tag_921_};
return _res;
}
else
{
lean_object* v___x_922_; uint8_t v___x_923_; 
lean_inc_ref(v_env_918_);
v___x_922_ = l_Lean_Environment_setExporting(v_env_918_, v___x_919_);
v___x_923_ = l_Lean_Environment_contains(v___x_922_, v_declHint_913_, v_isExporting_920_);
if (v___x_923_ == 0)
{
uint8_t v_tag_924_; 
lean_dec_ref(v___x_922_);
lean_dec_ref(v_env_918_);
lean_dec(v_declHint_913_);
v_tag_924_ = 0;
struct lean_results_1 _res = {v_msg_912_, v_tag_924_};
return _res;
}
else
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v_c_930_; lean_object* v___x_931_; 
v___x_925_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_926_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_927_ = l_Lean_Options_empty;
lean_inc_ref(v___x_922_);
v___x_928_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_928_, 0, v___x_922_);
lean_ctor_set(v___x_928_, 1, v___x_925_);
lean_ctor_set(v___x_928_, 2, v___x_926_);
lean_ctor_set(v___x_928_, 3, v___x_927_);
lean_inc(v_declHint_913_);
v___x_929_ = l_Lean_MessageData_ofConstName(v_declHint_913_, v___x_919_);
v_c_930_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_930_, 0, v___x_928_);
lean_ctor_set(v_c_930_, 1, v___x_929_);
v___x_931_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_922_, v_declHint_913_);
lean_dec_ref(v___x_922_);
if (!lean_is_scalar(v___x_931_))
{
lean_object* v_val_939_; lean_object* v___x_940_; lean_object* v_modules_941_; lean_object* v_moduleNames_942_; lean_object* v_mod_943_; uint8_t v___x_956_; 
v_val_939_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_val_939_);
lean_dec_ref_known(v___x_931_, 1);
v___x_940_ = l_Lean_Environment_header(v_env_918_);
lean_dec_ref(v_env_918_);
v_modules_941_ = lean_ctor_get(v___x_940_, 3);
lean_inc_ref(v_modules_941_);
v_moduleNames_942_ = lean_ctor_get(v___x_940_, 4);
lean_inc_ref(v_moduleNames_942_);
lean_dec_ref(v___x_940_);
v_mod_943_ = lean_array_get(v___x_916_, v_moduleNames_942_, v_val_939_);
lean_dec_ref(v_moduleNames_942_);
v___x_956_ = l_Lean_isPrivateName(v_declHint_913_);
lean_dec(v_declHint_913_);
if (v___x_956_ == 0)
{
lean_object* v___x_957_; uint8_t v___x_958_; 
v___x_957_ = lean_array_get_size(v_modules_941_);
v___x_958_ = lean_nat_dec_lt(v_val_939_, v___x_957_);
if (v___x_958_ == 0)
{
lean_dec_ref(v_modules_941_);
lean_dec(v_val_939_);
goto v___jp_944_;
}
else
{
lean_object* v___x_959_; lean_object* v_toImport_960_; uint8_t v_isExported_961_; 
v___x_959_ = lean_array_fget(v_modules_941_, v_val_939_);
lean_dec(v_val_939_);
lean_dec_ref(v_modules_941_);
v_toImport_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc_ref(v_toImport_960_);
lean_dec(v___x_959_);
v_isExported_961_ = lean_ctor_get_uint8(v_toImport_960_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_960_);
if (v_isExported_961_ == 0)
{
goto v___jp_944_;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; uint8_t v_tag_975_; 
v___x_962_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16);
v___x_963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
lean_ctor_set(v___x_963_, 1, v_c_930_);
v___x_964_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18);
v___x_965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_965_, 0, v___x_963_);
lean_ctor_set(v___x_965_, 1, v___x_964_);
v___x_966_ = l_Lean_MessageData_ofName(v_mod_943_);
lean_inc_ref(v___x_966_);
v___x_967_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_967_, 0, v___x_965_);
lean_ctor_set(v___x_967_, 1, v___x_966_);
v___x_968_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20);
v___x_969_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_967_);
lean_ctor_set(v___x_969_, 1, v___x_968_);
v___x_970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
lean_ctor_set(v___x_970_, 1, v___x_966_);
v___x_971_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22);
v___x_972_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_972_, 0, v___x_970_);
lean_ctor_set(v___x_972_, 1, v___x_971_);
v___x_973_ = l_Lean_MessageData_note(v___x_972_);
v___x_974_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_974_, 0, v_msg_912_);
lean_ctor_set(v___x_974_, 1, v___x_973_);
v_tag_975_ = 0;
struct lean_results_1 _res = {v___x_974_, v_tag_975_};
return _res;
}
}
}
else
{
lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; uint8_t v_tag_986_; 
lean_dec_ref(v_modules_941_);
lean_dec(v_val_939_);
v___x_976_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6);
v___x_977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
lean_ctor_set(v___x_977_, 1, v_c_930_);
v___x_978_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24);
v___x_979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_977_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
v___x_980_ = l_Lean_MessageData_ofName(v_mod_943_);
v___x_981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_979_);
lean_ctor_set(v___x_981_, 1, v___x_980_);
v___x_982_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26);
v___x_983_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_983_, 0, v___x_981_);
lean_ctor_set(v___x_983_, 1, v___x_982_);
v___x_984_ = l_Lean_MessageData_note(v___x_983_);
v___x_985_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_985_, 0, v_msg_912_);
lean_ctor_set(v___x_985_, 1, v___x_984_);
v_tag_986_ = 0;
struct lean_results_1 _res = {v___x_985_, v_tag_986_};
return _res;
}
v___jp_944_:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v_tag_955_; 
v___x_945_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10);
v___x_946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_946_, 0, v___x_945_);
lean_ctor_set(v___x_946_, 1, v_c_930_);
v___x_947_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12);
v___x_948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_948_, 0, v___x_946_);
lean_ctor_set(v___x_948_, 1, v___x_947_);
v___x_949_ = l_Lean_MessageData_ofName(v_mod_943_);
v___x_950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_948_);
lean_ctor_set(v___x_950_, 1, v___x_949_);
v___x_951_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14);
v___x_952_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_952_, 0, v___x_950_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = l_Lean_MessageData_note(v___x_952_);
v___x_954_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_954_, 0, v_msg_912_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v___x_954_, v_tag_955_};
return _res;
}
}
else
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; uint8_t v_tag_938_; 
lean_dec_ref(v_env_918_);
lean_dec(v_declHint_913_);
v___x_932_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6);
v___x_933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v_c_930_);
v___x_934_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8);
v___x_935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = l_Lean_MessageData_note(v___x_935_);
v___x_937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_937_, 0, v_msg_912_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v_tag_938_ = 0;
struct lean_results_1 _res = {v___x_937_, v_tag_938_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_987_; 
lean_dec_ref(v_env_918_);
lean_dec(v_declHint_913_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v_msg_912_, v_tag_987_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_988_, lean_object* v_declHint_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_988_, v_declHint_989_, v___y_990_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_990_);
return v_res_992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8(lean_object* v_msg_993_, lean_object* v_declHint_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v___y_998_; uint8_t v___y_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v_tag_1002_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_993_, v_declHint_994_, v___y_996_);
v___y_998_ = _res.v0;
v___y_999_ = _res.v1;
}
v___x_1000_ = l_Lean_unknownIdentifierMessageTag;
v___x_1001_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
lean_ctor_set(v___x_1001_, 1, v___y_998_);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8___boxed(lean_object* v_msg_1003_, lean_object* v_declHint_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_){
_start:
{
lean_object* v_res_1008_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8(v_msg_1003_, v_declHint_1004_, v___y_1005_, v___y_1006_);
v_res_1008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1008_, 0, _res.v0);
}
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
return v_res_1008_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12(lean_object* v_msgData_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v___x_1013_; lean_object* v_toCold_1014_; lean_object* v_env_1015_; lean_object* v_options_1016_; uint8_t v___x_1017_; lean_object* v_env_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; uint8_t v_tag_1025_; 
v___x_1013_ = lean_st_ref_get(v___y_1011_);
v_toCold_1014_ = lean_ctor_get(v___y_1010_, 0);
v_env_1015_ = lean_ctor_get(v___x_1013_, 0);
lean_inc_ref(v_env_1015_);
lean_dec(v___x_1013_);
v_options_1016_ = lean_ctor_get(v_toCold_1014_, 2);
v___x_1017_ = 0;
v_env_1018_ = l_Lean_Environment_setRecordingDeps(v_env_1015_, v___x_1017_);
v___x_1019_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_1020_ = lean_unsigned_to_nat(32u);
v___x_1021_ = lean_mk_empty_array_with_capacity(v___x_1020_);
lean_dec_ref(v___x_1021_);
v___x_1022_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4);
lean_inc_ref(v_options_1016_);
v___x_1023_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1023_, 0, v_env_1018_);
lean_ctor_set(v___x_1023_, 1, v___x_1019_);
lean_ctor_set(v___x_1023_, 2, v___x_1022_);
lean_ctor_set(v___x_1023_, 3, v_options_1016_);
v___x_1024_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v_msgData_1009_);
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1024_, v_tag_1025_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12___boxed(lean_object* v_msgData_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v_res_1030_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12(v_msgData_1026_, v___y_1027_, v___y_1028_);
v_res_1030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1030_, 0, _res.v0);
}
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
return v_res_1030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(lean_object* v_msg_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_){
_start:
{
lean_object* v_ref_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; lean_object* v___x_1038_; uint8_t v_tag_1039_; 
v_ref_1035_ = lean_ctor_get(v___y_1032_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11_spec__12(v_msg_1031_, v___y_1032_, v___y_1033_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
lean_inc(v_ref_1035_);
v___x_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1038_, 0, v_ref_1035_);
lean_ctor_set(v___x_1038_, 1, v___y_1036_);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg___boxed(lean_object* v_msg_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
lean_object* v_res_1044_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_msg_1040_, v___y_1041_, v___y_1042_);
v_res_1044_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1044_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
return v_res_1044_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(lean_object* v_ref_1045_, lean_object* v_msg_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v_toCold_1050_; lean_object* v_currRecDepth_1051_; lean_object* v_ref_1052_; uint16_t v_optionFlags_1053_; uint8_t v_suppressElabErrors_1054_; uint8_t v_checkDeprecated_1055_; uint8_t v_isRecordingDeps_1056_; lean_object* v_ref_1057_; lean_object* v___x_1058_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v_toCold_1050_ = lean_ctor_get(v___y_1047_, 0);
v_currRecDepth_1051_ = lean_ctor_get(v___y_1047_, 1);
v_ref_1052_ = lean_ctor_get(v___y_1047_, 2);
v_optionFlags_1053_ = lean_ctor_get_uint16(v___y_1047_, sizeof(void*)*3);
v_suppressElabErrors_1054_ = lean_ctor_get_uint8(v___y_1047_, sizeof(void*)*3 + 2);
v_checkDeprecated_1055_ = lean_ctor_get_uint8(v___y_1047_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1056_ = lean_ctor_get_uint8(v___y_1047_, sizeof(void*)*3 + 4);
v_ref_1057_ = l_Lean_replaceRef(v_ref_1045_, v_ref_1052_);
lean_inc(v_currRecDepth_1051_);
lean_inc_ref(v_toCold_1050_);
v___x_1058_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1058_, 0, v_toCold_1050_);
lean_ctor_set(v___x_1058_, 1, v_currRecDepth_1051_);
lean_ctor_set(v___x_1058_, 2, v_ref_1057_);
lean_ctor_set_uint16(v___x_1058_, sizeof(void*)*3, v_optionFlags_1053_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*3 + 2, v_suppressElabErrors_1054_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*3 + 3, v_checkDeprecated_1055_);
lean_ctor_set_uint8(v___x_1058_, sizeof(void*)*3 + 4, v_isRecordingDeps_1056_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_msg_1046_, v___x_1058_, v___y_1048_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
lean_dec_ref_known(v___x_1058_, 3);
struct lean_results_1 _res = {v___y_1059_, v___y_1060_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_ref_1061_, lean_object* v_msg_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v_res_1066_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_1061_, v_msg_1062_, v___y_1063_, v___y_1064_);
v_res_1066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1066_, 0, _res.v0);
}
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
lean_dec(v_ref_1061_);
return v_res_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_ref_1067_, lean_object* v_msg_1068_, lean_object* v_declHint_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
lean_object* v___y_1073_; uint8_t v___y_1074_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8(v_msg_1068_, v_declHint_1069_, v___y_1070_, v___y_1071_);
v___y_1073_ = _res.v0;
v___y_1074_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_1067_, v___y_1073_, v___y_1070_, v___y_1071_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_ref_1077_, lean_object* v_msg_1078_, lean_object* v_declHint_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v_res_1083_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1077_, v_msg_1078_, v_declHint_1079_, v___y_1080_, v___y_1081_);
v_res_1083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1083_, 0, _res.v0);
}
lean_dec(v___y_1081_);
lean_dec_ref(v___y_1080_);
lean_dec(v_ref_1077_);
return v_res_1083_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__0));
v___x_1086_ = l_Lean_stringToMessageData(v___x_1085_);
return v___x_1086_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__2));
v___x_1089_ = l_Lean_stringToMessageData(v___x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_1090_, lean_object* v_constName_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
lean_object* v___x_1095_; uint8_t v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1095_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_1096_ = 0;
lean_inc(v_constName_1091_);
v___x_1097_ = l_Lean_MessageData_ofConstName(v_constName_1091_, v___x_1096_);
v___x_1098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1095_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
v___x_1099_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_1100_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1098_);
lean_ctor_set(v___x_1100_, 1, v___x_1099_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1090_, v___x_1100_, v_constName_1091_, v___y_1092_, v___y_1093_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1103_, lean_object* v_constName_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg(v_ref_1103_, v_constName_1104_, v___y_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
lean_dec_ref(v___y_1105_);
lean_dec(v_ref_1103_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg(lean_object* v_constName_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v_ref_1113_; 
v_ref_1113_ = lean_ctor_get(v___y_1110_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg(v_ref_1113_, v_constName_1109_, v___y_1110_, v___y_1111_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg___boxed(lean_object* v_constName_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_){
_start:
{
lean_object* v_res_1120_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg(v_constName_1116_, v___y_1117_, v___y_1118_);
v_res_1120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1120_, 0, _res.v0);
}
lean_dec(v___y_1118_);
lean_dec_ref(v___y_1117_);
return v_res_1120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1(lean_object* v_constName_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v___x_1125_; lean_object* v_env_1126_; uint8_t v___x_1127_; lean_object* v___x_1128_; 
v___x_1125_ = lean_st_ref_get(v___y_1123_);
v_env_1126_ = lean_ctor_get(v___x_1125_, 0);
lean_inc_ref(v_env_1126_);
lean_dec(v___x_1125_);
v___x_1127_ = 0;
v___x_1128_ = l_Lean_Environment_findConstVal_x3f(v_env_1126_, v_constName_1121_, v___x_1127_);
lean_dec_ref(v_env_1126_);
if (!lean_is_scalar(v___x_1128_))
{
lean_object* v_val_1131_; uint8_t v_tag_1132_; 
lean_dec(v_constName_1121_);
v_val_1131_ = lean_ctor_get(v___x_1128_, 0);
lean_inc(v_val_1131_);
lean_dec_ref_known(v___x_1128_, 1);
v_tag_1132_ = 0;
struct lean_results_1 _res = {v_val_1131_, v_tag_1132_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg(v_constName_1121_, v___y_1122_, v___y_1123_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1___boxed(lean_object* v_constName_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_res_1137_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1(v_constName_1133_, v___y_1134_, v___y_1135_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
return v_res_1137_;
}
}
static uint64_t _init_l_Lean_validateDefEqAttr___closed__2(void){
_start:
{
lean_object* v___x_1145_; uint64_t v___x_1146_; 
v___x_1145_ = ((lean_object*)(l_Lean_validateDefEqAttr___closed__1));
v___x_1146_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1145_);
return v___x_1146_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__3(void){
_start:
{
uint64_t v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1147_ = lean_uint64_once(&l_Lean_validateDefEqAttr___closed__2, &l_Lean_validateDefEqAttr___closed__2_once, _init_l_Lean_validateDefEqAttr___closed__2);
v___x_1148_ = ((lean_object*)(l_Lean_validateDefEqAttr___closed__1));
v___x_1149_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
lean_ctor_set_uint64(v___x_1149_, sizeof(void*)*1, v___x_1147_);
return v___x_1149_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__4(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__0);
v___x_1151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
return v___x_1151_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__5(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; 
v___x_1152_ = lean_box(1);
v___x_1153_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_1154_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1155_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1154_);
lean_ctor_set(v___x_1155_, 1, v___x_1153_);
lean_ctor_set(v___x_1155_, 2, v___x_1152_);
return v___x_1155_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__7(void){
_start:
{
uint8_t v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; uint8_t v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1158_ = 1;
v___x_1159_ = lean_unsigned_to_nat(0u);
v___x_1160_ = lean_box(0);
v___x_1161_ = ((lean_object*)(l_Lean_validateDefEqAttr___closed__6));
v___x_1162_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__5, &l_Lean_validateDefEqAttr___closed__5_once, _init_l_Lean_validateDefEqAttr___closed__5);
v___x_1163_ = lean_box(1);
v___x_1164_ = 0;
v___x_1165_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__3, &l_Lean_validateDefEqAttr___closed__3_once, _init_l_Lean_validateDefEqAttr___closed__3);
v___x_1166_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1166_, 0, v___x_1165_);
lean_ctor_set(v___x_1166_, 1, v___x_1163_);
lean_ctor_set(v___x_1166_, 2, v___x_1162_);
lean_ctor_set(v___x_1166_, 3, v___x_1161_);
lean_ctor_set(v___x_1166_, 4, v___x_1160_);
lean_ctor_set(v___x_1166_, 5, v___x_1159_);
lean_ctor_set(v___x_1166_, 6, v___x_1160_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*7, v___x_1164_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*7 + 1, v___x_1164_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*7 + 2, v___x_1164_);
lean_ctor_set_uint8(v___x_1166_, sizeof(void*)*7 + 3, v___x_1158_);
return v___x_1166_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__8(void){
_start:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
v___x_1167_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1168_ = lean_unsigned_to_nat(0u);
v___x_1169_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v___x_1168_);
lean_ctor_set(v___x_1169_, 2, v___x_1168_);
lean_ctor_set(v___x_1169_, 3, v___x_1168_);
lean_ctor_set(v___x_1169_, 4, v___x_1167_);
lean_ctor_set(v___x_1169_, 5, v___x_1167_);
lean_ctor_set(v___x_1169_, 6, v___x_1167_);
lean_ctor_set(v___x_1169_, 7, v___x_1167_);
lean_ctor_set(v___x_1169_, 8, v___x_1167_);
lean_ctor_set(v___x_1169_, 9, v___x_1167_);
lean_ctor_set(v___x_1169_, 10, v___x_1167_);
return v___x_1169_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__9(void){
_start:
{
lean_object* v___x_1170_; lean_object* v___x_1171_; 
v___x_1170_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
return v___x_1171_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__10(void){
_start:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1172_ = lean_unsigned_to_nat(0u);
v___x_1173_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1174_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
lean_ctor_set(v___x_1174_, 2, v___x_1172_);
return v___x_1174_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__11(void){
_start:
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; 
v___x_1175_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_validateDefEqAttr_spec__3___closed__0);
v___x_1176_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__3);
v___x_1177_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__10, &l_Lean_validateDefEqAttr___closed__10_once, _init_l_Lean_validateDefEqAttr___closed__10);
v___x_1178_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__9, &l_Lean_validateDefEqAttr___closed__9_once, _init_l_Lean_validateDefEqAttr___closed__9);
v___x_1179_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1180_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0);
v___x_1181_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1180_);
lean_ctor_set(v___x_1181_, 1, v___x_1179_);
lean_ctor_set(v___x_1181_, 2, v___x_1178_);
lean_ctor_set(v___x_1181_, 3, v___x_1179_);
lean_ctor_set(v___x_1181_, 4, v___x_1179_);
lean_ctor_set(v___x_1181_, 5, v___x_1179_);
lean_ctor_set(v___x_1181_, 6, v___x_1177_);
lean_ctor_set(v___x_1181_, 7, v___x_1176_);
lean_ctor_set(v___x_1181_, 8, v___x_1175_);
return v___x_1181_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__12(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__4, &l_Lean_validateDefEqAttr___closed__4_once, _init_l_Lean_validateDefEqAttr___closed__4);
v___x_1183_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1183_, 0, v___x_1182_);
lean_ctor_set(v___x_1183_, 1, v___x_1182_);
lean_ctor_set(v___x_1183_, 2, v___x_1182_);
lean_ctor_set(v___x_1183_, 3, v___x_1182_);
lean_ctor_set(v___x_1183_, 4, v___x_1182_);
return v___x_1183_;
}
}
static lean_object* _init_l_Lean_validateDefEqAttr___closed__13(void){
_start:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v___x_1189_; 
v___x_1184_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__12, &l_Lean_validateDefEqAttr___closed__12_once, _init_l_Lean_validateDefEqAttr___closed__12);
v___x_1185_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_1186_ = lean_box(1);
v___x_1187_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__11, &l_Lean_validateDefEqAttr___closed__11_once, _init_l_Lean_validateDefEqAttr___closed__11);
v___x_1188_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__8, &l_Lean_validateDefEqAttr___closed__8_once, _init_l_Lean_validateDefEqAttr___closed__8);
v___x_1189_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
lean_ctor_set(v___x_1189_, 1, v___x_1187_);
lean_ctor_set(v___x_1189_, 2, v___x_1186_);
lean_ctor_set(v___x_1189_, 3, v___x_1185_);
lean_ctor_set(v___x_1189_, 4, v___x_1184_);
return v___x_1189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_validateDefEqAttr(lean_object* v_declName_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v___f_1194_; lean_object* v___y_1195_; uint8_t v___y_1196_; 
v___f_1194_ = ((lean_object*)(l_Lean_validateDefEqAttr___closed__0));
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1(v_declName_1190_, v_a_1191_, v_a_1192_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v_type_1197_; lean_object* v___x_1198_; lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; 
v_type_1197_ = lean_ctor_get(v___y_1195_, 2);
lean_inc_ref(v_type_1197_);
lean_dec(v___y_1195_);
v___x_1198_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__7, &l_Lean_validateDefEqAttr___closed__7_once, _init_l_Lean_validateDefEqAttr___closed__7);
v___x_1199_ = lean_obj_once(&l_Lean_validateDefEqAttr___closed__13, &l_Lean_validateDefEqAttr___closed__13_once, _init_l_Lean_validateDefEqAttr___closed__13);
v___x_1200_ = lean_st_mk_ref(v___x_1199_);
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(v_type_1197_, v___f_1194_, v___x_1198_, v___x_1200_, v_a_1191_, v_a_1192_);
v___y_1201_ = _res.v0;
v___y_1202_ = _res.v1;
}
if (v___y_1202_ == 0)
{
lean_object* v___x_1203_; uint8_t v_tag_1204_; 
v___x_1203_ = lean_st_ref_get(v___x_1200_);
lean_dec(v___x_1200_);
lean_dec(v___x_1203_);
v_tag_1204_ = 0;
struct lean_results_1 _res = {v___y_1201_, v_tag_1204_};
return _res;
}
else
{
lean_dec(v___x_1200_);
struct lean_results_1 _res = {v___y_1201_, v___y_1202_};
return _res;
}
}
else
{
uint8_t v_tag_1205_; 
v_tag_1205_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_validateDefEqAttr___boxed(lean_object* v_declName_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_){
_start:
{
lean_object* v_res_1210_; 
{
struct lean_results_1 _res = l_Lean_validateDefEqAttr(v_declName_1206_, v_a_1207_, v_a_1208_);
v_res_1210_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1210_, 0, _res.v0);
}
lean_dec(v_a_1208_);
lean_dec_ref(v_a_1207_);
return v_res_1210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0(lean_object* v_00_u03b1_1211_, lean_object* v_x_1212_, uint8_t v_when_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(v_x_1212_, v_when_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___boxed(lean_object* v_00_u03b1_1221_, lean_object* v_x_1222_, lean_object* v_when_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
uint8_t v_when_boxed_1229_; lean_object* v_res_1230_; 
v_when_boxed_1229_ = lean_unbox(v_when_1223_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0(v_00_u03b1_1221_, v_x_1222_, v_when_boxed_1229_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_);
v_res_1230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1230_, 0, _res.v0);
}
lean_dec(v___y_1227_);
lean_dec_ref(v___y_1226_);
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2_spec__4(lean_object* v_00_u03b2_1231_){
_start:
{
lean_object* v___x_1232_; 
v___x_1232_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0);
return v___x_1232_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2___redArg(){
_start:
{
lean_object* v___x_1234_; 
v___x_1234_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2___redArg___boxed(lean_object* v___dummy_1235_){
_start:
{
lean_object* v_res_1236_; 
v_res_1236_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2___redArg();
return v_res_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_validateDefEqAttr_spec__2(lean_object* v_00_u03b2_1237_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__0);
return v___x_1238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0(lean_object* v_00_u03b1_1239_, lean_object* v_x_1240_, uint8_t v_isExporting_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg(v_x_1240_, v_isExporting_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1249_, lean_object* v_x_1250_, lean_object* v_isExporting_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
uint8_t v_isExporting_boxed_1257_; lean_object* v_res_1258_; 
v_isExporting_boxed_1257_ = lean_unbox(v_isExporting_1251_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0(v_00_u03b1_1249_, v_x_1250_, v_isExporting_boxed_1257_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
v_res_1258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1258_, 0, _res.v0);
}
lean_dec(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v___y_1253_);
lean_dec_ref(v___y_1252_);
return v_res_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2(lean_object* v_00_u03b1_1259_, lean_object* v_constName_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___redArg(v_constName_1260_, v___y_1261_, v___y_1262_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1266_, lean_object* v_constName_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2(v_00_u03b1_1266_, v_constName_1267_, v___y_1268_, v___y_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_1272_, lean_object* v_ref_1273_, lean_object* v_constName_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg(v_ref_1273_, v_constName_1274_, v___y_1275_, v___y_1276_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_1280_, lean_object* v_ref_1281_, lean_object* v_constName_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
lean_object* v_res_1286_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4(v_00_u03b1_1280_, v_ref_1281_, v_constName_1282_, v___y_1283_, v___y_1284_);
v_res_1286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1286_, 0, _res.v0);
}
lean_dec(v___y_1284_);
lean_dec_ref(v___y_1283_);
lean_dec(v_ref_1281_);
return v_res_1286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b1_1287_, lean_object* v_ref_1288_, lean_object* v_msg_1289_, lean_object* v_declHint_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___redArg(v_ref_1288_, v_msg_1289_, v_declHint_1290_, v___y_1291_, v___y_1292_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1296_, lean_object* v_ref_1297_, lean_object* v_msg_1298_, lean_object* v_declHint_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_){
_start:
{
lean_object* v_res_1303_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7(v_00_u03b1_1296_, v_ref_1297_, v_msg_1298_, v_declHint_1299_, v___y_1300_, v___y_1301_);
v_res_1303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1303_, 0, _res.v0);
}
lean_dec(v___y_1301_);
lean_dec_ref(v___y_1300_);
lean_dec(v_ref_1297_);
return v_res_1303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9(lean_object* v_msg_1304_, lean_object* v_declHint_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_1304_, v_declHint_1305_, v___y_1307_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_1311_, lean_object* v_declHint_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_){
_start:
{
lean_object* v_res_1316_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9(v_msg_1311_, v_declHint_1312_, v___y_1313_, v___y_1314_);
v_res_1316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1316_, 0, _res.v0);
}
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
return v_res_1316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_1317_, lean_object* v_ref_1318_, lean_object* v_msg_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___redArg(v_ref_1318_, v_msg_1319_, v___y_1320_, v___y_1321_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1325_, lean_object* v_ref_1326_, lean_object* v_msg_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
lean_object* v_res_1331_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9(v_00_u03b1_1325_, v_ref_1326_, v_msg_1327_, v___y_1328_, v___y_1329_);
v_res_1331_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1331_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v_ref_1326_);
return v_res_1331_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(lean_object* v_00_u03b1_1332_, lean_object* v_msg_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v_msg_1333_, v___y_1334_, v___y_1335_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___boxed(lean_object* v_00_u03b1_1339_, lean_object* v_msg_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v_res_1344_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11(v_00_u03b1_1339_, v_msg_1340_, v___y_1341_, v___y_1342_);
v_res_1344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1344_, 0, _res.v0);
}
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
return v_res_1344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; uint8_t v___x_1361_; lean_object* v___x_1362_; uint8_t v___x_1363_; 
v___x_1357_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__1_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1358_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1359_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1360_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1361_ = 0;
v___x_1362_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1363_ = 0;
return l_Lean_registerTagAttribute(v___x_1357_, v___x_1358_, v___x_1359_, v___x_1360_, v___x_1361_, v___x_1362_, v___x_1363_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2____boxed(lean_object* v_a_1366_){
_start:
{
lean_object* v_res_1367_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_();
v_res_1367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1367_, 0, _res.v0);
}
return v_res_1367_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1(){
_start:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1371_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_1370_, v___x_1371_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___boxed(lean_object* v_a_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1();
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3(){
_start:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1402_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1403_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1402_, v___x_1403_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___boxed(lean_object* v_a_1406_){
_start:
{
lean_object* v_res_1407_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3();
v_res_1407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1407_, 0, _res.v0);
}
return v_res_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___lam__0(lean_object* v_addEntryFn_1408_, lean_object* v_decl_1409_, lean_object* v_s_1410_){
_start:
{
lean_object* v_importedEntries_1411_; lean_object* v_state_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1420_; 
v_importedEntries_1411_ = lean_ctor_get(v_s_1410_, 0);
v_state_1412_ = lean_ctor_get(v_s_1410_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_s_1410_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1414_ = v_s_1410_;
v_isShared_1415_ = v_isSharedCheck_1420_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_state_1412_);
lean_inc(v_importedEntries_1411_);
lean_dec(v_s_1410_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1420_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v_state_1416_; lean_object* v___x_1418_; 
v_state_1416_ = lean_apply_2(v_addEntryFn_1408_, v_state_1412_, v_decl_1409_);
if (v_isShared_1415_ == 0)
{
lean_ctor_set(v___x_1414_, 1, v_state_1416_);
v___x_1418_ = v___x_1414_;
goto v_reusejp_1417_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v_importedEntries_1411_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_state_1416_);
v___x_1418_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1417_;
}
v_reusejp_1417_:
{
return v___x_1418_;
}
}
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; 
v___x_1422_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__0));
v___x_1423_ = l_Lean_stringToMessageData(v___x_1422_);
return v___x_1423_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1425_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__2));
v___x_1426_ = l_Lean_stringToMessageData(v___x_1425_);
return v___x_1426_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__4));
v___x_1429_ = l_Lean_stringToMessageData(v___x_1428_);
return v___x_1429_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; 
v___x_1431_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__6));
v___x_1432_ = l_Lean_stringToMessageData(v___x_1431_);
return v___x_1432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg(lean_object* v_attrName_1433_, lean_object* v_declName_1434_, lean_object* v_asyncPrefix_x3f_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v___y_1440_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1435_))
{
lean_object* v_val_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v_val_1455_ = lean_ctor_get(v_asyncPrefix_x3f_1435_, 0);
lean_inc(v_val_1455_);
lean_dec_ref_known(v_asyncPrefix_x3f_1435_, 1);
v___x_1456_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7);
v___x_1457_ = l_Lean_MessageData_ofName(v_val_1455_);
v___x_1458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1456_);
lean_ctor_set(v___x_1458_, 1, v___x_1457_);
v___x_1459_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_1460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___y_1440_ = v___x_1460_;
goto v___jp_1439_;
}
else
{
lean_object* v___x_1454_; 
v___x_1454_ = l_Lean_MessageData_nil;
v___y_1440_ = v___x_1454_;
goto v___jp_1439_;
}
v___jp_1439_:
{
lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; uint8_t v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1441_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1);
v___x_1442_ = l_Lean_MessageData_ofName(v_attrName_1433_);
v___x_1443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1441_);
lean_ctor_set(v___x_1443_, 1, v___x_1442_);
v___x_1444_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3);
v___x_1445_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = 0;
v___x_1447_ = l_Lean_MessageData_ofConstName(v_declName_1434_, v___x_1446_);
v___x_1448_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1448_, 0, v___x_1445_);
lean_ctor_set(v___x_1448_, 1, v___x_1447_);
v___x_1449_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5);
v___x_1450_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1450_, 0, v___x_1448_);
lean_ctor_set(v___x_1450_, 1, v___x_1449_);
v___x_1451_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v___y_1440_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v___x_1451_, v___y_1436_, v___y_1437_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___boxed(lean_object* v_attrName_1461_, lean_object* v_declName_1462_, lean_object* v_asyncPrefix_x3f_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
lean_object* v_res_1467_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg(v_attrName_1461_, v_declName_1462_, v_asyncPrefix_x3f_1463_, v___y_1464_, v___y_1465_);
v_res_1467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1467_, 0, _res.v0);
}
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
return v_res_1467_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1469_; lean_object* v___x_1470_; 
v___x_1469_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__0));
v___x_1470_ = l_Lean_stringToMessageData(v___x_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg(lean_object* v_attrName_1471_, lean_object* v_declName_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; uint8_t v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; 
v___x_1476_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1);
v___x_1477_ = l_Lean_MessageData_ofName(v_attrName_1471_);
v___x_1478_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1478_, 0, v___x_1476_);
lean_ctor_set(v___x_1478_, 1, v___x_1477_);
v___x_1479_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3);
v___x_1480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
v___x_1481_ = 0;
v___x_1482_ = l_Lean_MessageData_ofConstName(v_declName_1472_, v___x_1481_);
v___x_1483_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1483_, 0, v___x_1480_);
lean_ctor_set(v___x_1483_, 1, v___x_1482_);
v___x_1484_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1);
v___x_1485_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1483_);
lean_ctor_set(v___x_1485_, 1, v___x_1484_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__9_spec__11___redArg(v___x_1485_, v___y_1473_, v___y_1474_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___boxed(lean_object* v_attrName_1488_, lean_object* v_declName_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v_res_1493_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg(v_attrName_1488_, v_declName_1489_, v___y_1490_, v___y_1491_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0(lean_object* v_attr_1494_, lean_object* v_decl_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v___y_1500_; lean_object* v___y_1501_; lean_object* v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1516_; lean_object* v___x_1538_; lean_object* v_env_1539_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___x_1553_; 
v___x_1538_ = lean_st_ref_get(v___y_1497_);
v_env_1539_ = lean_ctor_get(v___x_1538_, 0);
lean_inc_ref(v_env_1539_);
lean_dec(v___x_1538_);
v___x_1553_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1539_, v_decl_1495_);
if (!lean_is_scalar(v___x_1553_))
{
lean_object* v_attr_1554_; lean_object* v_toAttributeImplCore_1555_; lean_object* v_name_1556_; 
lean_dec_ref_known(v___x_1553_, 1);
lean_dec_ref(v_env_1539_);
v_attr_1554_ = lean_ctor_get(v_attr_1494_, 0);
lean_inc_ref(v_attr_1554_);
lean_dec_ref(v_attr_1494_);
v_toAttributeImplCore_1555_ = lean_ctor_get(v_attr_1554_, 0);
lean_inc_ref(v_toAttributeImplCore_1555_);
lean_dec_ref(v_attr_1554_);
v_name_1556_ = lean_ctor_get(v_toAttributeImplCore_1555_, 1);
lean_inc(v_name_1556_);
lean_dec_ref(v_toAttributeImplCore_1555_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg(v_name_1556_, v_decl_1495_, v___y_1496_, v___y_1497_);
}
else
{
v___y_1541_ = v___y_1496_;
v___y_1542_ = v___y_1497_;
goto v___jp_1540_;
}
v___jp_1499_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; uint8_t v_tag_1514_; 
v___x_1511_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
v___x_1512_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1512_, 0, v___y_1510_);
lean_ctor_set(v___x_1512_, 1, v___y_1503_);
lean_ctor_set(v___x_1512_, 2, v___y_1505_);
lean_ctor_set(v___x_1512_, 3, v___y_1502_);
lean_ctor_set(v___x_1512_, 4, v___y_1506_);
lean_ctor_set(v___x_1512_, 5, v___x_1511_);
lean_ctor_set(v___x_1512_, 6, v___y_1500_);
lean_ctor_set(v___x_1512_, 7, v___y_1504_);
lean_ctor_set(v___x_1512_, 8, v___y_1501_);
lean_ctor_set(v___x_1512_, 9, v___y_1508_);
v___x_1513_ = lean_st_ref_put(v___y_1509_, v___x_1512_);
v_tag_1514_ = 0;
struct lean_results_1 _res = {v___y_1507_, v_tag_1514_};
return _res;
}
v___jp_1515_:
{
lean_object* v___x_1517_; lean_object* v_ext_1518_; lean_object* v_toEnvExtension_1519_; lean_object* v_env_1520_; lean_object* v_nextMacroScope_1521_; lean_object* v_ngen_1522_; lean_object* v_auxDeclNGen_1523_; lean_object* v_traceState_1524_; lean_object* v_recordedDeps_1525_; lean_object* v_messages_1526_; lean_object* v_infoState_1527_; lean_object* v_snapshotTasks_1528_; lean_object* v_addEntryFn_1529_; lean_object* v_asyncMode_1530_; uint8_t v_logWrites_1531_; lean_object* v___x_1532_; lean_object* v___f_1533_; uint8_t v___x_1534_; 
v___x_1517_ = lean_st_ref_take(v___y_1516_);
v_ext_1518_ = lean_ctor_get(v_attr_1494_, 1);
lean_inc_ref(v_ext_1518_);
lean_dec_ref(v_attr_1494_);
v_toEnvExtension_1519_ = lean_ctor_get(v_ext_1518_, 0);
lean_inc_ref(v_toEnvExtension_1519_);
v_env_1520_ = lean_ctor_get(v___x_1517_, 0);
lean_inc_ref(v_env_1520_);
v_nextMacroScope_1521_ = lean_ctor_get(v___x_1517_, 1);
lean_inc(v_nextMacroScope_1521_);
v_ngen_1522_ = lean_ctor_get(v___x_1517_, 2);
lean_inc_ref(v_ngen_1522_);
v_auxDeclNGen_1523_ = lean_ctor_get(v___x_1517_, 3);
lean_inc_ref(v_auxDeclNGen_1523_);
v_traceState_1524_ = lean_ctor_get(v___x_1517_, 4);
lean_inc_ref(v_traceState_1524_);
v_recordedDeps_1525_ = lean_ctor_get(v___x_1517_, 6);
lean_inc_ref(v_recordedDeps_1525_);
v_messages_1526_ = lean_ctor_get(v___x_1517_, 7);
lean_inc_ref(v_messages_1526_);
v_infoState_1527_ = lean_ctor_get(v___x_1517_, 8);
lean_inc_ref(v_infoState_1527_);
v_snapshotTasks_1528_ = lean_ctor_get(v___x_1517_, 9);
lean_inc_ref(v_snapshotTasks_1528_);
lean_dec(v___x_1517_);
v_addEntryFn_1529_ = lean_ctor_get(v_ext_1518_, 3);
lean_inc(v_addEntryFn_1529_);
lean_dec_ref(v_ext_1518_);
v_asyncMode_1530_ = lean_ctor_get(v_toEnvExtension_1519_, 2);
lean_inc(v_asyncMode_1530_);
v_logWrites_1531_ = lean_ctor_get_uint8(v_toEnvExtension_1519_, sizeof(void*)*6);
v___x_1532_ = lean_box(0);
lean_inc(v_decl_1495_);
v___f_1533_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___lam__0), 3, 2);
lean_closure_set(v___f_1533_, 0, v_addEntryFn_1529_);
lean_closure_set(v___f_1533_, 1, v_decl_1495_);
v___x_1534_ = 1;
if (v_logWrites_1531_ == 0)
{
lean_object* v___x_1535_; 
v___x_1535_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1519_, v_env_1520_, v___f_1533_, v_asyncMode_1530_, v_decl_1495_, v___x_1534_);
lean_dec(v_asyncMode_1530_);
v___y_1500_ = v_recordedDeps_1525_;
v___y_1501_ = v_infoState_1527_;
v___y_1502_ = v_auxDeclNGen_1523_;
v___y_1503_ = v_nextMacroScope_1521_;
v___y_1504_ = v_messages_1526_;
v___y_1505_ = v_ngen_1522_;
v___y_1506_ = v_traceState_1524_;
v___y_1507_ = v___x_1532_;
v___y_1508_ = v_snapshotTasks_1528_;
v___y_1509_ = v___y_1516_;
v___y_1510_ = v___x_1535_;
goto v___jp_1499_;
}
else
{
lean_object* v___x_1536_; lean_object* v___x_1537_; 
lean_inc_ref(v_toEnvExtension_1519_);
v___x_1536_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1519_, v_env_1520_);
lean_dec_ref(v_env_1520_);
v___x_1537_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1519_, v___x_1536_, v___f_1533_, v_asyncMode_1530_, v_decl_1495_, v___x_1534_);
lean_dec(v_asyncMode_1530_);
v___y_1500_ = v_recordedDeps_1525_;
v___y_1501_ = v_infoState_1527_;
v___y_1502_ = v_auxDeclNGen_1523_;
v___y_1503_ = v_nextMacroScope_1521_;
v___y_1504_ = v_messages_1526_;
v___y_1505_ = v_ngen_1522_;
v___y_1506_ = v_traceState_1524_;
v___y_1507_ = v___x_1532_;
v___y_1508_ = v_snapshotTasks_1528_;
v___y_1509_ = v___y_1516_;
v___y_1510_ = v___x_1537_;
goto v___jp_1499_;
}
}
v___jp_1540_:
{
lean_object* v_ext_1543_; lean_object* v_toEnvExtension_1544_; lean_object* v_attr_1545_; lean_object* v_asyncMode_1546_; uint8_t v___x_1547_; 
v_ext_1543_ = lean_ctor_get(v_attr_1494_, 1);
v_toEnvExtension_1544_ = lean_ctor_get(v_ext_1543_, 0);
v_attr_1545_ = lean_ctor_get(v_attr_1494_, 0);
v_asyncMode_1546_ = lean_ctor_get(v_toEnvExtension_1544_, 2);
lean_inc(v_decl_1495_);
lean_inc_ref(v_env_1539_);
v___x_1547_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_1539_, v_decl_1495_, v_asyncMode_1546_);
if (v___x_1547_ == 0)
{
lean_object* v_toAttributeImplCore_1548_; lean_object* v_name_1549_; lean_object* v___x_1550_; 
lean_inc_ref(v_attr_1545_);
lean_dec_ref(v_attr_1494_);
v_toAttributeImplCore_1548_ = lean_ctor_get(v_attr_1545_, 0);
lean_inc_ref(v_toAttributeImplCore_1548_);
lean_dec_ref(v_attr_1545_);
v_name_1549_ = lean_ctor_get(v_toAttributeImplCore_1548_, 1);
lean_inc(v_name_1549_);
lean_dec_ref(v_toAttributeImplCore_1548_);
v___x_1550_ = l_Lean_Environment_asyncPrefix_x3f(v_env_1539_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg(v_name_1549_, v_decl_1495_, v___x_1550_, v___y_1541_, v___y_1542_);
}
else
{
lean_dec_ref(v_env_1539_);
v___y_1516_ = v___y_1542_;
goto v___jp_1515_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___boxed(lean_object* v_attr_1559_, lean_object* v_decl_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_){
_start:
{
lean_object* v_res_1564_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0(v_attr_1559_, v_decl_1560_, v___y_1561_, v___y_1562_);
v_res_1564_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1564_, 0, _res.v0);
}
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
return v_res_1564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_(lean_object* v_declName_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
lean_object* v___y_1569_; uint8_t v___y_1570_; 
lean_inc(v_declName_1565_);
{
struct lean_results_1 _res = l_Lean_validateDefEqAttr(v_declName_1565_, v___y_1566_, v___y_1567_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
if (v___y_1570_ == 0)
{
lean_object* v___x_1571_; 
lean_dec(v___y_1569_);
v___x_1571_ = l_Lean_backwardDefeqAttr;
return l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0(v___x_1571_, v_declName_1565_, v___y_1566_, v___y_1567_);
}
else
{
lean_dec(v_declName_1565_);
struct lean_results_1 _res = {v___y_1569_, v___y_1570_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed(lean_object* v_declName_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_initFn___lam__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_(v_declName_1574_, v___y_1575_, v___y_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
return v_res_1578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_1589_; lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; uint8_t v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v___f_1589_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__0_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1590_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__2_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1591_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__3_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1592_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1593_ = 0;
v___x_1594_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__6_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2_));
v___x_1595_ = 0;
return l_Lean_registerTagAttribute(v___x_1590_, v___x_1591_, v___f_1589_, v___x_1592_, v___x_1593_, v___x_1594_, v___x_1595_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed(lean_object* v_a_1598_){
_start:
{
lean_object* v_res_1599_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_();
v_res_1599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1599_, 0, _res.v0);
}
return v_res_1599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_00_u03b1_1600_, lean_object* v_attrName_1601_, lean_object* v_declName_1602_, lean_object* v_asyncPrefix_x3f_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg(v_attrName_1601_, v_declName_1602_, v_asyncPrefix_x3f_1603_, v___y_1604_, v___y_1605_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_00_u03b1_1609_, lean_object* v_attrName_1610_, lean_object* v_declName_1611_, lean_object* v_asyncPrefix_x3f_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_){
_start:
{
lean_object* v_res_1616_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0(v_00_u03b1_1609_, v_attrName_1610_, v_declName_1611_, v_asyncPrefix_x3f_1612_, v___y_1613_, v___y_1614_);
v_res_1616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1616_, 0, _res.v0);
}
lean_dec(v___y_1614_);
lean_dec_ref(v___y_1613_);
return v_res_1616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_00_u03b1_1617_, lean_object* v_attrName_1618_, lean_object* v_declName_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg(v_attrName_1618_, v_declName_1619_, v___y_1620_, v___y_1621_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_00_u03b1_1625_, lean_object* v_attrName_1626_, lean_object* v_declName_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_){
_start:
{
lean_object* v_res_1631_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1(v_00_u03b1_1625_, v_attrName_1626_, v_declName_1627_, v___y_1628_, v___y_1629_);
v_res_1631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1631_, 0, _res.v0);
}
lean_dec(v___y_1629_);
lean_dec_ref(v___y_1628_);
return v_res_1631_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1(){
_start:
{
lean_object* v___x_1634_; lean_object* v___x_1635_; 
v___x_1634_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1635_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_1634_, v___x_1635_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___boxed(lean_object* v_a_1638_){
_start:
{
lean_object* v_res_1639_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1();
v_res_1639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1639_, 0, _res.v0);
}
return v_res_1639_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3(){
_start:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_initFn___closed__5_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2_));
v___x_1667_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1666_, v___x_1667_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___boxed(lean_object* v_a_1670_){
_start:
{
lean_object* v_res_1671_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3();
v_res_1671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1671_, 0, _res.v0);
}
return v_res_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg(lean_object* v_type_1683_, lean_object* v_proof_1684_, lean_object* v_a_1685_){
_start:
{
if (lean_ptr_tag(v_type_1683_) == 7)
{
if (lean_ptr_tag(v_proof_1684_) == 6)
{
lean_object* v_body_1687_; lean_object* v_body_1688_; 
v_body_1687_ = lean_ctor_get(v_type_1683_, 2);
v_body_1688_ = lean_ctor_get(v_proof_1684_, 2);
lean_inc_ref(v_body_1688_);
lean_dec_ref_known(v_proof_1684_, 3);
v_type_1683_ = v_body_1687_;
v_proof_1684_ = v_body_1688_;
goto _start;
}
else
{
uint8_t v___x_1691_; uint8_t v_tag_1692_; lean_object* v___x_1693_; 
lean_dec_ref(v_proof_1684_);
v___x_1691_ = 0;
v_tag_1692_ = 0;
v___x_1693_ = lean_box(v___x_1691_);
struct lean_results_1 _res = {v___x_1693_, v_tag_1692_};
return _res;
}
}
else
{
lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v___x_1694_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg___lam__0___closed__1));
v___x_1695_ = lean_unsigned_to_nat(3u);
v___x_1696_ = l_Lean_Expr_isAppOfArity(v_type_1683_, v___x_1694_, v___x_1695_);
if (v___x_1696_ == 0)
{
uint8_t v_tag_1697_; lean_object* v___x_1698_; 
lean_dec_ref(v_proof_1684_);
v_tag_1697_ = 0;
v___x_1698_ = lean_box(v___x_1696_);
struct lean_results_1 _res = {v___x_1698_, v_tag_1697_};
return _res;
}
else
{
lean_object* v___x_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1699_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__1));
v___x_1700_ = lean_unsigned_to_nat(2u);
v___x_1701_ = l_Lean_Expr_isAppOfArity(v_proof_1684_, v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__3));
v___x_1703_ = l_Lean_Expr_isAppOfArity(v_proof_1684_, v___x_1702_, v___x_1700_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; 
v___x_1704_ = ((lean_object*)(l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___closed__5));
v___x_1705_ = lean_unsigned_to_nat(4u);
v___x_1706_ = l_Lean_Expr_isAppOfArity(v_proof_1684_, v___x_1704_, v___x_1705_);
if (v___x_1706_ == 0)
{
lean_object* v___x_1707_; uint8_t v___x_1708_; 
v___x_1707_ = l_Lean_Expr_getAppFn(v_proof_1684_);
lean_dec_ref(v_proof_1684_);
v___x_1708_ = l_Lean_Expr_isConst(v___x_1707_);
if (v___x_1708_ == 0)
{
uint8_t v_tag_1709_; lean_object* v___x_1710_; 
lean_dec_ref(v___x_1707_);
v_tag_1709_ = 0;
v___x_1710_ = lean_box(v___x_1708_);
struct lean_results_1 _res = {v___x_1710_, v_tag_1709_};
return _res;
}
else
{
lean_object* v___x_1711_; lean_object* v_env_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; uint8_t v___x_1715_; 
v___x_1711_ = lean_st_ref_get(v_a_1685_);
v_env_1712_ = lean_ctor_get(v___x_1711_, 0);
lean_inc_ref(v_env_1712_);
lean_dec(v___x_1711_);
v___x_1713_ = l_Lean_Expr_constName_x21(v___x_1707_);
lean_dec_ref(v___x_1707_);
v___x_1714_ = l_Lean_defeqAttr;
lean_inc(v___x_1713_);
v___x_1715_ = l_Lean_TagAttribute_hasTag(v___x_1714_, v_env_1712_, v___x_1713_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; uint8_t v___x_1717_; uint8_t v_tag_1718_; lean_object* v___x_1719_; 
v___x_1716_ = l_Lean_backwardDefeqAttr;
v___x_1717_ = l_Lean_TagAttribute_hasTag(v___x_1716_, v_env_1712_, v___x_1713_);
lean_dec_ref(v_env_1712_);
v_tag_1718_ = 0;
v___x_1719_ = lean_box(v___x_1717_);
struct lean_results_1 _res = {v___x_1719_, v_tag_1718_};
return _res;
}
else
{
uint8_t v_tag_1720_; lean_object* v___x_1721_; 
lean_dec(v___x_1713_);
lean_dec_ref(v_env_1712_);
v_tag_1720_ = 0;
v___x_1721_ = lean_box(v___x_1696_);
struct lean_results_1 _res = {v___x_1721_, v_tag_1720_};
return _res;
}
}
}
else
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lean_Expr_appArg_x21(v_proof_1684_);
lean_dec_ref(v_proof_1684_);
v_proof_1684_ = v___x_1722_;
goto _start;
}
}
else
{
uint8_t v_tag_1725_; lean_object* v___x_1726_; 
lean_dec_ref(v_proof_1684_);
v_tag_1725_ = 0;
v___x_1726_ = lean_box(v___x_1696_);
struct lean_results_1 _res = {v___x_1726_, v_tag_1725_};
return _res;
}
}
else
{
uint8_t v_tag_1727_; lean_object* v___x_1728_; 
lean_dec_ref(v_proof_1684_);
v_tag_1727_ = 0;
v___x_1728_ = lean_box(v___x_1696_);
struct lean_results_1 _res = {v___x_1728_, v_tag_1727_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg___boxed(lean_object* v_type_1729_, lean_object* v_proof_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
lean_object* v_res_1733_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg(v_type_1729_, v_proof_1730_, v_a_1731_);
v_res_1733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1733_, 0, _res.v0);
}
lean_dec(v_a_1731_);
lean_dec_ref(v_type_1729_);
return v_res_1733_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore(lean_object* v_type_1734_, lean_object* v_proof_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
return l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg(v_type_1734_, v_proof_1735_, v_a_1737_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___boxed(lean_object* v_type_1741_, lean_object* v_proof_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_){
_start:
{
lean_object* v_res_1746_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore(v_type_1741_, v_proof_1742_, v_a_1743_, v_a_1744_);
v_res_1746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1746_, 0, _res.v0);
}
lean_dec(v_a_1744_);
lean_dec_ref(v_a_1743_);
lean_dec_ref(v_type_1741_);
return v_res_1746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg(lean_object* v_attrName_1747_, lean_object* v_declName_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; uint8_t v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v___x_1754_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1);
v___x_1755_ = l_Lean_MessageData_ofName(v_attrName_1747_);
v___x_1756_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1756_, 0, v___x_1754_);
lean_ctor_set(v___x_1756_, 1, v___x_1755_);
v___x_1757_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3);
v___x_1758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1758_, 0, v___x_1756_);
lean_ctor_set(v___x_1758_, 1, v___x_1757_);
v___x_1759_ = 0;
v___x_1760_ = l_Lean_MessageData_ofConstName(v_declName_1748_, v___x_1759_);
v___x_1761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1758_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
v___x_1762_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__1___redArg___closed__1);
v___x_1763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1763_, 0, v___x_1761_);
lean_ctor_set(v___x_1763_, 1, v___x_1762_);
return l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v___x_1763_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg___boxed(lean_object* v_attrName_1766_, lean_object* v_declName_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
lean_object* v_res_1773_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg(v_attrName_1766_, v_declName_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
return v_res_1773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg(lean_object* v_attrName_1774_, lean_object* v_declName_1775_, lean_object* v_asyncPrefix_x3f_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
lean_object* v___y_1783_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_1776_))
{
lean_object* v_val_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v_val_1798_ = lean_ctor_get(v_asyncPrefix_x3f_1776_, 0);
lean_inc(v_val_1798_);
lean_dec_ref_known(v_asyncPrefix_x3f_1776_, 1);
v___x_1799_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__7);
v___x_1800_ = l_Lean_MessageData_ofName(v_val_1798_);
v___x_1801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1799_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___y_1783_ = v___x_1803_;
goto v___jp_1782_;
}
else
{
lean_object* v___x_1797_; 
v___x_1797_ = l_Lean_MessageData_nil;
v___y_1783_ = v___x_1797_;
goto v___jp_1782_;
}
v___jp_1782_:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; uint8_t v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1794_; 
v___x_1784_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__1);
v___x_1785_ = l_Lean_MessageData_ofName(v_attrName_1774_);
v___x_1786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1784_);
lean_ctor_set(v___x_1786_, 1, v___x_1785_);
v___x_1787_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__3);
v___x_1788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1786_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
v___x_1789_ = 0;
v___x_1790_ = l_Lean_MessageData_ofConstName(v_declName_1775_, v___x_1789_);
v___x_1791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1788_);
lean_ctor_set(v___x_1791_, 1, v___x_1790_);
v___x_1792_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0_spec__0___redArg___closed__5);
v___x_1793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1791_);
lean_ctor_set(v___x_1793_, 1, v___x_1792_);
v___x_1794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1794_, 0, v___x_1793_);
lean_ctor_set(v___x_1794_, 1, v___y_1783_);
return l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v___x_1794_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg___boxed(lean_object* v_attrName_1804_, lean_object* v_declName_1805_, lean_object* v_asyncPrefix_x3f_1806_, lean_object* v___y_1807_, lean_object* v___y_1808_, lean_object* v___y_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_){
_start:
{
lean_object* v_res_1812_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg(v_attrName_1804_, v_declName_1805_, v_asyncPrefix_x3f_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_);
v_res_1812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1812_, 0, _res.v0);
}
lean_dec(v___y_1810_);
lean_dec_ref(v___y_1809_);
lean_dec(v___y_1808_);
lean_dec_ref(v___y_1807_);
return v_res_1812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0(lean_object* v_attr_1813_, lean_object* v_decl_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_){
_start:
{
lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; lean_object* v___y_1825_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___x_1875_; lean_object* v_env_1876_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1880_; lean_object* v___y_1881_; lean_object* v___x_1892_; 
v___x_1875_ = lean_st_ref_get(v___y_1818_);
v_env_1876_ = lean_ctor_get(v___x_1875_, 0);
lean_inc_ref(v_env_1876_);
lean_dec(v___x_1875_);
v___x_1892_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1876_, v_decl_1814_);
if (!lean_is_scalar(v___x_1892_))
{
lean_object* v_attr_1893_; lean_object* v_toAttributeImplCore_1894_; lean_object* v_name_1895_; 
lean_dec_ref_known(v___x_1892_, 1);
lean_dec_ref(v_env_1876_);
v_attr_1893_ = lean_ctor_get(v_attr_1813_, 0);
lean_inc_ref(v_attr_1893_);
lean_dec_ref(v_attr_1813_);
v_toAttributeImplCore_1894_ = lean_ctor_get(v_attr_1893_, 0);
lean_inc_ref(v_toAttributeImplCore_1894_);
lean_dec_ref(v_attr_1893_);
v_name_1895_ = lean_ctor_get(v_toAttributeImplCore_1894_, 1);
lean_inc(v_name_1895_);
lean_dec_ref(v_toAttributeImplCore_1894_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg(v_name_1895_, v_decl_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_);
}
else
{
v___y_1878_ = v___y_1815_;
v___y_1879_ = v___y_1816_;
v___y_1880_ = v___y_1817_;
v___y_1881_ = v___y_1818_;
goto v___jp_1877_;
}
v___jp_1820_:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v_mctx_1836_; lean_object* v_zetaDeltaFVarIds_1837_; lean_object* v_postponed_1838_; lean_object* v_diag_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_1850_; 
v___x_1832_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
v___x_1833_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1833_, 0, v___y_1831_);
lean_ctor_set(v___x_1833_, 1, v___y_1824_);
lean_ctor_set(v___x_1833_, 2, v___y_1830_);
lean_ctor_set(v___x_1833_, 3, v___y_1825_);
lean_ctor_set(v___x_1833_, 4, v___y_1829_);
lean_ctor_set(v___x_1833_, 5, v___x_1832_);
lean_ctor_set(v___x_1833_, 6, v___y_1823_);
lean_ctor_set(v___x_1833_, 7, v___y_1822_);
lean_ctor_set(v___x_1833_, 8, v___y_1827_);
lean_ctor_set(v___x_1833_, 9, v___y_1821_);
v___x_1834_ = lean_st_ref_put(v___y_1826_, v___x_1833_);
v___x_1835_ = lean_st_ref_take(v___y_1828_);
v_mctx_1836_ = lean_ctor_get(v___x_1835_, 0);
v_zetaDeltaFVarIds_1837_ = lean_ctor_get(v___x_1835_, 2);
v_postponed_1838_ = lean_ctor_get(v___x_1835_, 3);
v_diag_1839_ = lean_ctor_get(v___x_1835_, 4);
v_isSharedCheck_1850_ = !lean_is_exclusive(v___x_1835_);
if (v_isSharedCheck_1850_ == 0)
{
lean_object* v_unused_1851_; 
v_unused_1851_ = lean_ctor_get(v___x_1835_, 1);
lean_dec(v_unused_1851_);
v___x_1841_ = v___x_1835_;
v_isShared_1842_ = v_isSharedCheck_1850_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_diag_1839_);
lean_inc(v_postponed_1838_);
lean_inc(v_zetaDeltaFVarIds_1837_);
lean_inc(v_mctx_1836_);
lean_dec(v___x_1835_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_1850_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1846_; 
v___x_1843_ = lean_box(0);
v___x_1844_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4);
if (v_isShared_1842_ == 0)
{
lean_ctor_set(v___x_1841_, 1, v___x_1844_);
v___x_1846_ = v___x_1841_;
goto v_reusejp_1845_;
}
else
{
lean_object* v_reuseFailAlloc_1849_; 
v_reuseFailAlloc_1849_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1849_, 0, v_mctx_1836_);
lean_ctor_set(v_reuseFailAlloc_1849_, 1, v___x_1844_);
lean_ctor_set(v_reuseFailAlloc_1849_, 2, v_zetaDeltaFVarIds_1837_);
lean_ctor_set(v_reuseFailAlloc_1849_, 3, v_postponed_1838_);
lean_ctor_set(v_reuseFailAlloc_1849_, 4, v_diag_1839_);
v___x_1846_ = v_reuseFailAlloc_1849_;
goto v_reusejp_1845_;
}
v_reusejp_1845_:
{
lean_object* v___x_1847_; uint8_t v_tag_1848_; 
v___x_1847_ = lean_st_ref_put(v___y_1828_, v___x_1846_);
v_tag_1848_ = 0;
struct lean_results_1 _res = {v___x_1843_, v_tag_1848_};
return _res;
}
}
}
v___jp_1852_:
{
lean_object* v___x_1855_; lean_object* v_ext_1856_; lean_object* v_toEnvExtension_1857_; lean_object* v_env_1858_; lean_object* v_nextMacroScope_1859_; lean_object* v_ngen_1860_; lean_object* v_auxDeclNGen_1861_; lean_object* v_traceState_1862_; lean_object* v_recordedDeps_1863_; lean_object* v_messages_1864_; lean_object* v_infoState_1865_; lean_object* v_snapshotTasks_1866_; lean_object* v_addEntryFn_1867_; lean_object* v_asyncMode_1868_; uint8_t v_logWrites_1869_; lean_object* v___f_1870_; uint8_t v___x_1871_; 
v___x_1855_ = lean_st_ref_take(v___y_1854_);
v_ext_1856_ = lean_ctor_get(v_attr_1813_, 1);
lean_inc_ref(v_ext_1856_);
lean_dec_ref(v_attr_1813_);
v_toEnvExtension_1857_ = lean_ctor_get(v_ext_1856_, 0);
lean_inc_ref(v_toEnvExtension_1857_);
v_env_1858_ = lean_ctor_get(v___x_1855_, 0);
lean_inc_ref(v_env_1858_);
v_nextMacroScope_1859_ = lean_ctor_get(v___x_1855_, 1);
lean_inc(v_nextMacroScope_1859_);
v_ngen_1860_ = lean_ctor_get(v___x_1855_, 2);
lean_inc_ref(v_ngen_1860_);
v_auxDeclNGen_1861_ = lean_ctor_get(v___x_1855_, 3);
lean_inc_ref(v_auxDeclNGen_1861_);
v_traceState_1862_ = lean_ctor_get(v___x_1855_, 4);
lean_inc_ref(v_traceState_1862_);
v_recordedDeps_1863_ = lean_ctor_get(v___x_1855_, 6);
lean_inc_ref(v_recordedDeps_1863_);
v_messages_1864_ = lean_ctor_get(v___x_1855_, 7);
lean_inc_ref(v_messages_1864_);
v_infoState_1865_ = lean_ctor_get(v___x_1855_, 8);
lean_inc_ref(v_infoState_1865_);
v_snapshotTasks_1866_ = lean_ctor_get(v___x_1855_, 9);
lean_inc_ref(v_snapshotTasks_1866_);
lean_dec(v___x_1855_);
v_addEntryFn_1867_ = lean_ctor_get(v_ext_1856_, 3);
lean_inc(v_addEntryFn_1867_);
lean_dec_ref(v_ext_1856_);
v_asyncMode_1868_ = lean_ctor_get(v_toEnvExtension_1857_, 2);
lean_inc(v_asyncMode_1868_);
v_logWrites_1869_ = lean_ctor_get_uint8(v_toEnvExtension_1857_, sizeof(void*)*6);
lean_inc(v_decl_1814_);
v___f_1870_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00__private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2__spec__0___lam__0), 3, 2);
lean_closure_set(v___f_1870_, 0, v_addEntryFn_1867_);
lean_closure_set(v___f_1870_, 1, v_decl_1814_);
v___x_1871_ = 1;
if (v_logWrites_1869_ == 0)
{
lean_object* v___x_1872_; 
v___x_1872_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1857_, v_env_1858_, v___f_1870_, v_asyncMode_1868_, v_decl_1814_, v___x_1871_);
lean_dec(v_asyncMode_1868_);
v___y_1821_ = v_snapshotTasks_1866_;
v___y_1822_ = v_messages_1864_;
v___y_1823_ = v_recordedDeps_1863_;
v___y_1824_ = v_nextMacroScope_1859_;
v___y_1825_ = v_auxDeclNGen_1861_;
v___y_1826_ = v___y_1854_;
v___y_1827_ = v_infoState_1865_;
v___y_1828_ = v___y_1853_;
v___y_1829_ = v_traceState_1862_;
v___y_1830_ = v_ngen_1860_;
v___y_1831_ = v___x_1872_;
goto v___jp_1820_;
}
else
{
lean_object* v___x_1873_; lean_object* v___x_1874_; 
lean_inc_ref(v_toEnvExtension_1857_);
v___x_1873_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1857_, v_env_1858_);
lean_dec_ref(v_env_1858_);
v___x_1874_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1857_, v___x_1873_, v___f_1870_, v_asyncMode_1868_, v_decl_1814_, v___x_1871_);
lean_dec(v_asyncMode_1868_);
v___y_1821_ = v_snapshotTasks_1866_;
v___y_1822_ = v_messages_1864_;
v___y_1823_ = v_recordedDeps_1863_;
v___y_1824_ = v_nextMacroScope_1859_;
v___y_1825_ = v_auxDeclNGen_1861_;
v___y_1826_ = v___y_1854_;
v___y_1827_ = v_infoState_1865_;
v___y_1828_ = v___y_1853_;
v___y_1829_ = v_traceState_1862_;
v___y_1830_ = v_ngen_1860_;
v___y_1831_ = v___x_1874_;
goto v___jp_1820_;
}
}
v___jp_1877_:
{
lean_object* v_ext_1882_; lean_object* v_toEnvExtension_1883_; lean_object* v_attr_1884_; lean_object* v_asyncMode_1885_; uint8_t v___x_1886_; 
v_ext_1882_ = lean_ctor_get(v_attr_1813_, 1);
v_toEnvExtension_1883_ = lean_ctor_get(v_ext_1882_, 0);
v_attr_1884_ = lean_ctor_get(v_attr_1813_, 0);
v_asyncMode_1885_ = lean_ctor_get(v_toEnvExtension_1883_, 2);
lean_inc(v_decl_1814_);
lean_inc_ref(v_env_1876_);
v___x_1886_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_1876_, v_decl_1814_, v_asyncMode_1885_);
if (v___x_1886_ == 0)
{
lean_object* v_toAttributeImplCore_1887_; lean_object* v_name_1888_; lean_object* v___x_1889_; 
lean_inc_ref(v_attr_1884_);
lean_dec_ref(v_attr_1813_);
v_toAttributeImplCore_1887_ = lean_ctor_get(v_attr_1884_, 0);
lean_inc_ref(v_toAttributeImplCore_1887_);
lean_dec_ref(v_attr_1884_);
v_name_1888_ = lean_ctor_get(v_toAttributeImplCore_1887_, 1);
lean_inc(v_name_1888_);
lean_dec_ref(v_toAttributeImplCore_1887_);
v___x_1889_ = l_Lean_Environment_asyncPrefix_x3f(v_env_1876_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg(v_name_1888_, v_decl_1814_, v___x_1889_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_);
}
else
{
lean_dec_ref(v_env_1876_);
v___y_1853_ = v___y_1879_;
v___y_1854_ = v___y_1881_;
goto v___jp_1852_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0___boxed(lean_object* v_attr_1898_, lean_object* v_decl_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0(v_attr_1898_, v_decl_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg(lean_object* v_msg_1906_, lean_object* v_declHint_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v_env_1912_; uint8_t v___x_1913_; 
v___x_1910_ = lean_box(0);
v___x_1911_ = lean_st_ref_get(v___y_1908_);
v_env_1912_ = lean_ctor_get(v___x_1911_, 0);
lean_inc_ref(v_env_1912_);
lean_dec(v___x_1911_);
v___x_1913_ = l_Lean_Name_isAnonymous(v_declHint_1907_);
if (v___x_1913_ == 0)
{
uint8_t v_isExporting_1914_; 
v_isExporting_1914_ = lean_ctor_get_uint8(v_env_1912_, sizeof(void*)*13);
if (v_isExporting_1914_ == 0)
{
uint8_t v_tag_1915_; 
lean_dec_ref(v_env_1912_);
lean_dec(v_declHint_1907_);
v_tag_1915_ = 0;
struct lean_results_1 _res = {v_msg_1906_, v_tag_1915_};
return _res;
}
else
{
lean_object* v___x_1916_; uint8_t v___x_1917_; 
lean_inc_ref(v_env_1912_);
v___x_1916_ = l_Lean_Environment_setExporting(v_env_1912_, v___x_1913_);
v___x_1917_ = l_Lean_Environment_contains(v___x_1916_, v_declHint_1907_, v_isExporting_1914_);
if (v___x_1917_ == 0)
{
uint8_t v_tag_1918_; 
lean_dec_ref(v___x_1916_);
lean_dec_ref(v_env_1912_);
lean_dec(v_declHint_1907_);
v_tag_1918_ = 0;
struct lean_results_1 _res = {v_msg_1906_, v_tag_1918_};
return _res;
}
else
{
lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v_c_1926_; lean_object* v___x_1927_; 
v___x_1919_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_1920_ = lean_unsigned_to_nat(32u);
v___x_1921_ = lean_mk_empty_array_with_capacity(v___x_1920_);
lean_dec_ref(v___x_1921_);
v___x_1922_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_1923_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1916_);
v___x_1924_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1924_, 0, v___x_1916_);
lean_ctor_set(v___x_1924_, 1, v___x_1919_);
lean_ctor_set(v___x_1924_, 2, v___x_1922_);
lean_ctor_set(v___x_1924_, 3, v___x_1923_);
lean_inc(v_declHint_1907_);
v___x_1925_ = l_Lean_MessageData_ofConstName(v_declHint_1907_, v___x_1913_);
v_c_1926_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1926_, 0, v___x_1924_);
lean_ctor_set(v_c_1926_, 1, v___x_1925_);
v___x_1927_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1916_, v_declHint_1907_);
lean_dec_ref(v___x_1916_);
if (!lean_is_scalar(v___x_1927_))
{
lean_object* v_val_1935_; lean_object* v___x_1936_; lean_object* v_modules_1937_; lean_object* v_moduleNames_1938_; lean_object* v_mod_1939_; uint8_t v___x_1952_; 
v_val_1935_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_val_1935_);
lean_dec_ref_known(v___x_1927_, 1);
v___x_1936_ = l_Lean_Environment_header(v_env_1912_);
lean_dec_ref(v_env_1912_);
v_modules_1937_ = lean_ctor_get(v___x_1936_, 3);
lean_inc_ref(v_modules_1937_);
v_moduleNames_1938_ = lean_ctor_get(v___x_1936_, 4);
lean_inc_ref(v_moduleNames_1938_);
lean_dec_ref(v___x_1936_);
v_mod_1939_ = lean_array_get(v___x_1910_, v_moduleNames_1938_, v_val_1935_);
lean_dec_ref(v_moduleNames_1938_);
v___x_1952_ = l_Lean_isPrivateName(v_declHint_1907_);
lean_dec(v_declHint_1907_);
if (v___x_1952_ == 0)
{
lean_object* v___x_1953_; uint8_t v___x_1954_; 
v___x_1953_ = lean_array_get_size(v_modules_1937_);
v___x_1954_ = lean_nat_dec_lt(v_val_1935_, v___x_1953_);
if (v___x_1954_ == 0)
{
lean_dec_ref(v_modules_1937_);
lean_dec(v_val_1935_);
goto v___jp_1940_;
}
else
{
lean_object* v___x_1955_; lean_object* v_toImport_1956_; uint8_t v_isExported_1957_; 
v___x_1955_ = lean_array_fget(v_modules_1937_, v_val_1935_);
lean_dec(v_val_1935_);
lean_dec_ref(v_modules_1937_);
v_toImport_1956_ = lean_ctor_get(v___x_1955_, 0);
lean_inc_ref(v_toImport_1956_);
lean_dec(v___x_1955_);
v_isExported_1957_ = lean_ctor_get_uint8(v_toImport_1956_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1956_);
if (v_isExported_1957_ == 0)
{
goto v___jp_1940_;
}
else
{
lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; uint8_t v_tag_1971_; 
v___x_1958_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__16);
v___x_1959_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1959_, 0, v___x_1958_);
lean_ctor_set(v___x_1959_, 1, v_c_1926_);
v___x_1960_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__18);
v___x_1961_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1961_, 0, v___x_1959_);
lean_ctor_set(v___x_1961_, 1, v___x_1960_);
v___x_1962_ = l_Lean_MessageData_ofName(v_mod_1939_);
lean_inc_ref(v___x_1962_);
v___x_1963_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1963_, 0, v___x_1961_);
lean_ctor_set(v___x_1963_, 1, v___x_1962_);
v___x_1964_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__20);
v___x_1965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1965_, 0, v___x_1963_);
lean_ctor_set(v___x_1965_, 1, v___x_1964_);
v___x_1966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1966_, 0, v___x_1965_);
lean_ctor_set(v___x_1966_, 1, v___x_1962_);
v___x_1967_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__22);
v___x_1968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1968_, 0, v___x_1966_);
lean_ctor_set(v___x_1968_, 1, v___x_1967_);
v___x_1969_ = l_Lean_MessageData_note(v___x_1968_);
v___x_1970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1970_, 0, v_msg_1906_);
lean_ctor_set(v___x_1970_, 1, v___x_1969_);
v_tag_1971_ = 0;
struct lean_results_1 _res = {v___x_1970_, v_tag_1971_};
return _res;
}
}
}
else
{
lean_object* v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; uint8_t v_tag_1982_; 
lean_dec_ref(v_modules_1937_);
lean_dec(v_val_1935_);
v___x_1972_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6);
v___x_1973_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1973_, 0, v___x_1972_);
lean_ctor_set(v___x_1973_, 1, v_c_1926_);
v___x_1974_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__24);
v___x_1975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1975_, 0, v___x_1973_);
lean_ctor_set(v___x_1975_, 1, v___x_1974_);
v___x_1976_ = l_Lean_MessageData_ofName(v_mod_1939_);
v___x_1977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1975_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
v___x_1978_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__26);
v___x_1979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1977_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
v___x_1980_ = l_Lean_MessageData_note(v___x_1979_);
v___x_1981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1981_, 0, v_msg_1906_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
v_tag_1982_ = 0;
struct lean_results_1 _res = {v___x_1981_, v_tag_1982_};
return _res;
}
v___jp_1940_:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; uint8_t v_tag_1951_; 
v___x_1941_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__10);
v___x_1942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1941_);
lean_ctor_set(v___x_1942_, 1, v_c_1926_);
v___x_1943_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__12);
v___x_1944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1944_, 0, v___x_1942_);
lean_ctor_set(v___x_1944_, 1, v___x_1943_);
v___x_1945_ = l_Lean_MessageData_ofName(v_mod_1939_);
v___x_1946_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1946_, 0, v___x_1944_);
lean_ctor_set(v___x_1946_, 1, v___x_1945_);
v___x_1947_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__14);
v___x_1948_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1948_, 0, v___x_1946_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
v___x_1949_ = l_Lean_MessageData_note(v___x_1948_);
v___x_1950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1950_, 0, v_msg_1906_);
lean_ctor_set(v___x_1950_, 1, v___x_1949_);
v_tag_1951_ = 0;
struct lean_results_1 _res = {v___x_1950_, v_tag_1951_};
return _res;
}
}
else
{
lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; uint8_t v_tag_1934_; 
lean_dec_ref(v_env_1912_);
lean_dec(v_declHint_1907_);
v___x_1928_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__6);
v___x_1929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1929_, 0, v___x_1928_);
lean_ctor_set(v___x_1929_, 1, v_c_1926_);
v___x_1930_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4_spec__7_spec__8_spec__9___redArg___closed__8);
v___x_1931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1929_);
lean_ctor_set(v___x_1931_, 1, v___x_1930_);
v___x_1932_ = l_Lean_MessageData_note(v___x_1931_);
v___x_1933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1933_, 0, v_msg_1906_);
lean_ctor_set(v___x_1933_, 1, v___x_1932_);
v_tag_1934_ = 0;
struct lean_results_1 _res = {v___x_1933_, v_tag_1934_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1983_; 
lean_dec_ref(v_env_1912_);
lean_dec(v_declHint_1907_);
v_tag_1983_ = 0;
struct lean_results_1 _res = {v_msg_1906_, v_tag_1983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg___boxed(lean_object* v_msg_1984_, lean_object* v_declHint_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_){
_start:
{
lean_object* v_res_1988_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg(v_msg_1984_, v_declHint_1985_, v___y_1986_);
v_res_1988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1988_, 0, _res.v0);
}
lean_dec(v___y_1986_);
return v_res_1988_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9(lean_object* v_msg_1989_, lean_object* v_declHint_1990_, lean_object* v___y_1991_, lean_object* v___y_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_){
_start:
{
lean_object* v___y_1996_; uint8_t v___y_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; uint8_t v_tag_2000_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg(v_msg_1989_, v_declHint_1990_, v___y_1994_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
v___x_1998_ = l_Lean_unknownIdentifierMessageTag;
v___x_1999_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1999_, 0, v___x_1998_);
lean_ctor_set(v___x_1999_, 1, v___y_1996_);
v_tag_2000_ = 0;
struct lean_results_1 _res = {v___x_1999_, v_tag_2000_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9___boxed(lean_object* v_msg_2001_, lean_object* v_declHint_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_){
_start:
{
lean_object* v_res_2008_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9(v_msg_2001_, v_declHint_2002_, v___y_2003_, v___y_2004_, v___y_2005_, v___y_2006_);
v_res_2008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2008_, 0, _res.v0);
}
lean_dec(v___y_2006_);
lean_dec_ref(v___y_2005_);
lean_dec(v___y_2004_);
lean_dec_ref(v___y_2003_);
return v_res_2008_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg(lean_object* v_ref_2009_, lean_object* v_msg_2010_, lean_object* v___y_2011_, lean_object* v___y_2012_, lean_object* v___y_2013_, lean_object* v___y_2014_){
_start:
{
lean_object* v_toCold_2016_; lean_object* v_currRecDepth_2017_; lean_object* v_ref_2018_; uint16_t v_optionFlags_2019_; uint8_t v_suppressElabErrors_2020_; uint8_t v_checkDeprecated_2021_; uint8_t v_isRecordingDeps_2022_; lean_object* v_ref_2023_; lean_object* v___x_2024_; lean_object* v___y_2025_; uint8_t v___y_2026_; 
v_toCold_2016_ = lean_ctor_get(v___y_2013_, 0);
v_currRecDepth_2017_ = lean_ctor_get(v___y_2013_, 1);
v_ref_2018_ = lean_ctor_get(v___y_2013_, 2);
v_optionFlags_2019_ = lean_ctor_get_uint16(v___y_2013_, sizeof(void*)*3);
v_suppressElabErrors_2020_ = lean_ctor_get_uint8(v___y_2013_, sizeof(void*)*3 + 2);
v_checkDeprecated_2021_ = lean_ctor_get_uint8(v___y_2013_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2022_ = lean_ctor_get_uint8(v___y_2013_, sizeof(void*)*3 + 4);
v_ref_2023_ = l_Lean_replaceRef(v_ref_2009_, v_ref_2018_);
lean_inc(v_currRecDepth_2017_);
lean_inc_ref(v_toCold_2016_);
v___x_2024_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2024_, 0, v_toCold_2016_);
lean_ctor_set(v___x_2024_, 1, v_currRecDepth_2017_);
lean_ctor_set(v___x_2024_, 2, v_ref_2023_);
lean_ctor_set_uint16(v___x_2024_, sizeof(void*)*3, v_optionFlags_2019_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 2, v_suppressElabErrors_2020_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 3, v_checkDeprecated_2021_);
lean_ctor_set_uint8(v___x_2024_, sizeof(void*)*3 + 4, v_isRecordingDeps_2022_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0___redArg(v_msg_2010_, v___y_2011_, v___y_2012_, v___x_2024_, v___y_2014_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
lean_dec_ref_known(v___x_2024_, 3);
struct lean_results_1 _res = {v___y_2025_, v___y_2026_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg___boxed(lean_object* v_ref_2027_, lean_object* v_msg_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_){
_start:
{
lean_object* v_res_2034_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg(v_ref_2027_, v_msg_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_);
v_res_2034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2034_, 0, _res.v0);
}
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v_ref_2027_);
return v_res_2034_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg(lean_object* v_ref_2035_, lean_object* v_msg_2036_, lean_object* v_declHint_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_){
_start:
{
lean_object* v___y_2043_; uint8_t v___y_2044_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9(v_msg_2036_, v_declHint_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v___y_2043_ = _res.v0;
v___y_2044_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg(v_ref_2035_, v___y_2043_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg___boxed(lean_object* v_ref_2047_, lean_object* v_msg_2048_, lean_object* v_declHint_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_){
_start:
{
lean_object* v_res_2055_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg(v_ref_2047_, v_msg_2048_, v_declHint_2049_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
v_res_2055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2055_, 0, _res.v0);
}
lean_dec(v___y_2053_);
lean_dec_ref(v___y_2052_);
lean_dec(v___y_2051_);
lean_dec_ref(v___y_2050_);
lean_dec(v_ref_2047_);
return v_res_2055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg(lean_object* v_ref_2056_, lean_object* v_constName_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_){
_start:
{
lean_object* v___x_2063_; uint8_t v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
v___x_2063_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__1);
v___x_2064_ = 0;
lean_inc(v_constName_2057_);
v___x_2065_ = l_Lean_MessageData_ofConstName(v_constName_2057_, v___x_2064_);
v___x_2066_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2066_, 0, v___x_2063_);
lean_ctor_set(v___x_2066_, 1, v___x_2065_);
v___x_2067_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_validateDefEqAttr_spec__1_spec__2_spec__4___redArg___closed__3);
v___x_2068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2068_, 0, v___x_2066_);
lean_ctor_set(v___x_2068_, 1, v___x_2067_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg(v_ref_2056_, v___x_2068_, v_constName_2057_, v___y_2058_, v___y_2059_, v___y_2060_, v___y_2061_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg___boxed(lean_object* v_ref_2071_, lean_object* v_constName_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_){
_start:
{
lean_object* v_res_2078_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg(v_ref_2071_, v_constName_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
v_res_2078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2078_, 0, _res.v0);
}
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
lean_dec(v___y_2074_);
lean_dec_ref(v___y_2073_);
lean_dec(v_ref_2071_);
return v_res_2078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg(lean_object* v_constName_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
lean_object* v_ref_2085_; 
v_ref_2085_ = lean_ctor_get(v___y_2082_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg(v_ref_2085_, v_constName_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg___boxed(lean_object* v_constName_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_){
_start:
{
lean_object* v_res_2094_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg(v_constName_2088_, v___y_2089_, v___y_2090_, v___y_2091_, v___y_2092_);
v_res_2094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2094_, 0, _res.v0);
}
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
lean_dec(v___y_2090_);
lean_dec_ref(v___y_2089_);
return v_res_2094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1(lean_object* v_constName_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v___x_2101_; lean_object* v_env_2102_; uint8_t v___x_2103_; lean_object* v___x_2104_; 
v___x_2101_ = lean_st_ref_get(v___y_2099_);
v_env_2102_ = lean_ctor_get(v___x_2101_, 0);
lean_inc_ref(v_env_2102_);
lean_dec(v___x_2101_);
v___x_2103_ = 0;
v___x_2104_ = l_Lean_Environment_find_x3f(v_env_2102_, v_constName_2095_, v___x_2103_);
lean_dec_ref(v_env_2102_);
if (!lean_is_scalar(v___x_2104_))
{
lean_object* v_val_2107_; uint8_t v_tag_2108_; 
lean_dec(v_constName_2095_);
v_val_2107_ = lean_ctor_get(v___x_2104_, 0);
lean_inc(v_val_2107_);
lean_dec_ref_known(v___x_2104_, 1);
v_tag_2108_ = 0;
struct lean_results_1 _res = {v_val_2107_, v_tag_2108_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg(v_constName_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1___boxed(lean_object* v_constName_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_){
_start:
{
lean_object* v_res_2115_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1(v_constName_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_);
v_res_2115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2115_, 0, _res.v0);
}
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec_ref(v___y_2110_);
return v_res_2115_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10(lean_object* v_opts_2116_, lean_object* v_opt_2117_){
_start:
{
lean_object* v_name_2118_; lean_object* v_defValue_2119_; lean_object* v_map_2120_; lean_object* v___x_2121_; 
v_name_2118_ = lean_ctor_get(v_opt_2117_, 0);
v_defValue_2119_ = lean_ctor_get(v_opt_2117_, 1);
v_map_2120_ = lean_ctor_get(v_opts_2116_, 0);
v___x_2121_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2120_, v_name_2118_);
if (!lean_is_scalar(v___x_2121_))
{
lean_object* v_val_2123_; 
v_val_2123_ = lean_ctor_get(v___x_2121_, 0);
lean_inc(v_val_2123_);
lean_dec_ref_known(v___x_2121_, 1);
if (lean_obj_tag(v_val_2123_) == 1)
{
uint8_t v_v_2124_; 
v_v_2124_ = lean_ctor_get_uint8(v_val_2123_, 0);
lean_dec_ref_known(v_val_2123_, 0);
return v_v_2124_;
}
else
{
uint8_t v___x_2125_; 
lean_dec(v_val_2123_);
v___x_2125_ = lean_unbox(v_defValue_2119_);
return v___x_2125_;
}
}
else
{
uint8_t v___x_2122_; 
v___x_2122_ = lean_unbox(v_defValue_2119_);
return v___x_2122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10___boxed(lean_object* v_opts_2126_, lean_object* v_opt_2127_){
_start:
{
uint8_t v_res_2128_; lean_object* v_r_2129_; 
v_res_2128_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10(v_opts_2126_, v_opt_2127_);
lean_dec_ref(v_opt_2127_);
lean_dec_ref(v_opts_2126_);
v_r_2129_ = lean_box(v_res_2128_);
return v_r_2129_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0(uint8_t v_suppressElabErrors_2137_, lean_object* v_x_2138_){
_start:
{
if (lean_obj_tag(v_x_2138_) == 1)
{
lean_object* v_pre_2139_; 
v_pre_2139_ = lean_ctor_get(v_x_2138_, 0);
switch(lean_obj_tag(v_pre_2139_))
{
case 1:
{
lean_object* v_pre_2140_; 
v_pre_2140_ = lean_ctor_get(v_pre_2139_, 0);
switch(lean_obj_tag(v_pre_2140_))
{
case 0:
{
lean_object* v_str_2141_; lean_object* v_str_2142_; lean_object* v___x_2143_; uint8_t v___x_2144_; 
v_str_2141_ = lean_ctor_get(v_x_2138_, 1);
v_str_2142_ = lean_ctor_get(v_pre_2139_, 1);
v___x_2143_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__0));
v___x_2144_ = lean_string_dec_eq(v_str_2142_, v___x_2143_);
if (v___x_2144_ == 0)
{
lean_object* v___x_2145_; uint8_t v___x_2146_; 
v___x_2145_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__1));
v___x_2146_ = lean_string_dec_eq(v_str_2142_, v___x_2145_);
if (v___x_2146_ == 0)
{
return v___x_2146_;
}
else
{
lean_object* v___x_2147_; uint8_t v___x_2148_; 
v___x_2147_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__2));
v___x_2148_ = lean_string_dec_eq(v_str_2141_, v___x_2147_);
if (v___x_2148_ == 0)
{
return v___x_2148_;
}
else
{
return v_suppressElabErrors_2137_;
}
}
}
else
{
lean_object* v___x_2149_; uint8_t v___x_2150_; 
v___x_2149_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__3));
v___x_2150_ = lean_string_dec_eq(v_str_2141_, v___x_2149_);
if (v___x_2150_ == 0)
{
return v___x_2150_;
}
else
{
return v_suppressElabErrors_2137_;
}
}
}
case 1:
{
lean_object* v_pre_2151_; 
v_pre_2151_ = lean_ctor_get(v_pre_2140_, 0);
if (lean_obj_tag(v_pre_2151_) == 0)
{
lean_object* v_str_2152_; lean_object* v_str_2153_; lean_object* v_str_2154_; lean_object* v___x_2155_; uint8_t v___x_2156_; 
v_str_2152_ = lean_ctor_get(v_x_2138_, 1);
v_str_2153_ = lean_ctor_get(v_pre_2139_, 1);
v_str_2154_ = lean_ctor_get(v_pre_2140_, 1);
v___x_2155_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__4));
v___x_2156_ = lean_string_dec_eq(v_str_2154_, v___x_2155_);
if (v___x_2156_ == 0)
{
return v___x_2156_;
}
else
{
lean_object* v___x_2157_; uint8_t v___x_2158_; 
v___x_2157_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__5));
v___x_2158_ = lean_string_dec_eq(v_str_2153_, v___x_2157_);
if (v___x_2158_ == 0)
{
return v___x_2158_;
}
else
{
lean_object* v___x_2159_; uint8_t v___x_2160_; 
v___x_2159_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___closed__6));
v___x_2160_ = lean_string_dec_eq(v_str_2152_, v___x_2159_);
if (v___x_2160_ == 0)
{
return v___x_2160_;
}
else
{
return v_suppressElabErrors_2137_;
}
}
}
}
else
{
uint8_t v___x_2161_; 
v___x_2161_ = 0;
return v___x_2161_;
}
}
default: 
{
uint8_t v___x_2162_; 
v___x_2162_ = 0;
return v___x_2162_;
}
}
}
case 0:
{
lean_object* v_str_2163_; lean_object* v___x_2164_; uint8_t v___x_2165_; 
v_str_2163_ = lean_ctor_get(v_x_2138_, 1);
v___x_2164_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00__private_Lean_DefEqAttrib_0__Lean_isDefEqCareful_spec__1_spec__1___closed__0));
v___x_2165_ = lean_string_dec_eq(v_str_2163_, v___x_2164_);
if (v___x_2165_ == 0)
{
return v___x_2165_;
}
else
{
return v_suppressElabErrors_2137_;
}
}
default: 
{
uint8_t v___x_2166_; 
v___x_2166_ = 0;
return v___x_2166_;
}
}
}
else
{
uint8_t v___x_2167_; 
v___x_2167_ = 0;
return v___x_2167_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___boxed(lean_object* v_suppressElabErrors_2168_, lean_object* v_x_2169_){
_start:
{
uint8_t v_suppressElabErrors_boxed_2170_; uint8_t v_res_2171_; lean_object* v_r_2172_; 
v_suppressElabErrors_boxed_2170_ = lean_unbox(v_suppressElabErrors_2168_);
v_res_2171_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0(v_suppressElabErrors_boxed_2170_, v_x_2169_);
lean_dec(v_x_2169_);
v_r_2172_ = lean_box(v_res_2171_);
return v_r_2172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6(lean_object* v_ref_2174_, lean_object* v_msgData_2175_, uint8_t v_severity_2176_, uint8_t v_isSilent_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
lean_object* v___y_2184_; lean_object* v___y_2185_; lean_object* v___y_2186_; lean_object* v___y_2187_; lean_object* v___y_2188_; uint8_t v___y_2189_; uint8_t v___y_2190_; lean_object* v_toCold_2191_; lean_object* v___y_2192_; lean_object* v___y_2221_; lean_object* v___y_2222_; uint8_t v___y_2223_; lean_object* v___y_2224_; uint8_t v___y_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; lean_object* v___y_2228_; lean_object* v___y_2242_; uint8_t v___y_2243_; lean_object* v___y_2244_; lean_object* v___y_2245_; uint8_t v___y_2246_; uint8_t v___y_2247_; lean_object* v___y_2248_; uint8_t v___y_2252_; uint8_t v___y_2253_; uint8_t v___x_2263_; uint8_t v___y_2265_; uint8_t v___x_2271_; 
v___x_2263_ = 2;
v___x_2271_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2176_, v___x_2263_);
if (v___x_2271_ == 0)
{
v___y_2265_ = v___x_2271_;
goto v___jp_2264_;
}
else
{
uint8_t v___x_2272_; 
lean_inc_ref(v_msgData_2175_);
v___x_2272_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_2175_);
if (v___x_2272_ == 0)
{
v___y_2265_ = v___x_2272_;
goto v___jp_2264_;
}
else
{
lean_object* v___x_2273_; uint8_t v_tag_2274_; 
lean_dec_ref(v_msgData_2175_);
v___x_2273_ = lean_box(0);
v_tag_2274_ = 0;
struct lean_results_1 _res = {v___x_2273_, v_tag_2274_};
return _res;
}
}
v___jp_2183_:
{
lean_object* v_currNamespace_2193_; lean_object* v_openDecls_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v_env_2199_; lean_object* v_nextMacroScope_2200_; lean_object* v_ngen_2201_; lean_object* v_auxDeclNGen_2202_; lean_object* v_traceState_2203_; lean_object* v_cache_2204_; lean_object* v_recordedDeps_2205_; lean_object* v_messages_2206_; lean_object* v_infoState_2207_; lean_object* v_snapshotTasks_2208_; lean_object* v___x_2210_; uint8_t v_isShared_2211_; uint8_t v_isSharedCheck_2219_; 
v_currNamespace_2193_ = lean_ctor_get(v_toCold_2191_, 4);
v_openDecls_2194_ = lean_ctor_get(v_toCold_2191_, 5);
lean_inc(v_openDecls_2194_);
lean_inc(v_currNamespace_2193_);
v___x_2195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2195_, 0, v_currNamespace_2193_);
lean_ctor_set(v___x_2195_, 1, v_openDecls_2194_);
v___x_2196_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
lean_ctor_set(v___x_2196_, 1, v___y_2184_);
lean_inc_ref(v___y_2186_);
lean_inc_ref(v___y_2187_);
v___x_2197_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_2197_, 0, v___y_2187_);
lean_ctor_set(v___x_2197_, 1, v___y_2188_);
lean_ctor_set(v___x_2197_, 2, v___y_2185_);
lean_ctor_set(v___x_2197_, 3, v___y_2186_);
lean_ctor_set(v___x_2197_, 4, v___x_2196_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*5, v___y_2189_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*5 + 1, v___y_2190_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*5 + 2, v_isSilent_2177_);
v___x_2198_ = lean_st_ref_take(v___y_2192_);
v_env_2199_ = lean_ctor_get(v___x_2198_, 0);
v_nextMacroScope_2200_ = lean_ctor_get(v___x_2198_, 1);
v_ngen_2201_ = lean_ctor_get(v___x_2198_, 2);
v_auxDeclNGen_2202_ = lean_ctor_get(v___x_2198_, 3);
v_traceState_2203_ = lean_ctor_get(v___x_2198_, 4);
v_cache_2204_ = lean_ctor_get(v___x_2198_, 5);
v_recordedDeps_2205_ = lean_ctor_get(v___x_2198_, 6);
v_messages_2206_ = lean_ctor_get(v___x_2198_, 7);
v_infoState_2207_ = lean_ctor_get(v___x_2198_, 8);
v_snapshotTasks_2208_ = lean_ctor_get(v___x_2198_, 9);
v_isSharedCheck_2219_ = !lean_is_exclusive(v___x_2198_);
if (v_isSharedCheck_2219_ == 0)
{
v___x_2210_ = v___x_2198_;
v_isShared_2211_ = v_isSharedCheck_2219_;
goto v_resetjp_2209_;
}
else
{
lean_inc(v_snapshotTasks_2208_);
lean_inc(v_infoState_2207_);
lean_inc(v_messages_2206_);
lean_inc(v_recordedDeps_2205_);
lean_inc(v_cache_2204_);
lean_inc(v_traceState_2203_);
lean_inc(v_auxDeclNGen_2202_);
lean_inc(v_ngen_2201_);
lean_inc(v_nextMacroScope_2200_);
lean_inc(v_env_2199_);
lean_dec(v___x_2198_);
v___x_2210_ = lean_box(0);
v_isShared_2211_ = v_isSharedCheck_2219_;
goto v_resetjp_2209_;
}
v_resetjp_2209_:
{
lean_object* v___x_2212_; lean_object* v___x_2213_; lean_object* v___x_2215_; 
v___x_2212_ = lean_box(0);
v___x_2213_ = l_Lean_MessageLog_add(v___x_2197_, v_messages_2206_);
if (v_isShared_2211_ == 0)
{
lean_ctor_set(v___x_2210_, 7, v___x_2213_);
v___x_2215_ = v___x_2210_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v_env_2199_);
lean_ctor_set(v_reuseFailAlloc_2218_, 1, v_nextMacroScope_2200_);
lean_ctor_set(v_reuseFailAlloc_2218_, 2, v_ngen_2201_);
lean_ctor_set(v_reuseFailAlloc_2218_, 3, v_auxDeclNGen_2202_);
lean_ctor_set(v_reuseFailAlloc_2218_, 4, v_traceState_2203_);
lean_ctor_set(v_reuseFailAlloc_2218_, 5, v_cache_2204_);
lean_ctor_set(v_reuseFailAlloc_2218_, 6, v_recordedDeps_2205_);
lean_ctor_set(v_reuseFailAlloc_2218_, 7, v___x_2213_);
lean_ctor_set(v_reuseFailAlloc_2218_, 8, v_infoState_2207_);
lean_ctor_set(v_reuseFailAlloc_2218_, 9, v_snapshotTasks_2208_);
v___x_2215_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
lean_object* v___x_2216_; uint8_t v_tag_2217_; 
v___x_2216_ = lean_st_ref_put(v___y_2192_, v___x_2215_);
v_tag_2217_ = 0;
struct lean_results_1 _res = {v___x_2212_, v_tag_2217_};
return _res;
}
}
}
v___jp_2220_:
{
lean_object* v_fileName_2229_; lean_object* v_fileMap_2230_; lean_object* v___x_2231_; lean_object* v___y_2232_; uint8_t v___y_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; lean_object* v___x_2237_; 
v_fileName_2229_ = lean_ctor_get(v___y_2226_, 0);
v_fileMap_2230_ = lean_ctor_get(v___y_2226_, 1);
v___x_2231_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_2175_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs_spec__0_spec__0(v___x_2231_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_);
v___y_2232_ = _res.v0;
v___y_2233_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_2230_, 2);
v___x_2234_ = l_Lean_FileMap_toPosition(v_fileMap_2230_, v___y_2224_);
lean_dec(v___y_2224_);
v___x_2235_ = l_Lean_FileMap_toPosition(v_fileMap_2230_, v___y_2228_);
lean_dec(v___y_2228_);
v___x_2236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2236_, 0, v___x_2235_);
v___x_2237_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___closed__0));
if (v___y_2223_ == 0)
{
lean_dec_ref(v___y_2221_);
v___y_2184_ = v___y_2232_;
v___y_2185_ = v___x_2236_;
v___y_2186_ = v___x_2237_;
v___y_2187_ = v_fileName_2229_;
v___y_2188_ = v___x_2234_;
v___y_2189_ = v___y_2225_;
v___y_2190_ = v___y_2227_;
v_toCold_2191_ = v___y_2222_;
v___y_2192_ = v___y_2181_;
goto v___jp_2183_;
}
else
{
uint8_t v___x_2238_; 
lean_inc(v___y_2232_);
v___x_2238_ = l_Lean_MessageData_hasTag(v___y_2221_, v___y_2232_);
if (v___x_2238_ == 0)
{
lean_object* v___x_2239_; uint8_t v_tag_2240_; 
lean_dec_ref_known(v___x_2236_, 1);
lean_dec_ref(v___x_2234_);
lean_dec(v___y_2232_);
v___x_2239_ = lean_box(0);
v_tag_2240_ = 0;
struct lean_results_1 _res = {v___x_2239_, v_tag_2240_};
return _res;
}
else
{
v___y_2184_ = v___y_2232_;
v___y_2185_ = v___x_2236_;
v___y_2186_ = v___x_2237_;
v___y_2187_ = v_fileName_2229_;
v___y_2188_ = v___x_2234_;
v___y_2189_ = v___y_2225_;
v___y_2190_ = v___y_2227_;
v_toCold_2191_ = v___y_2222_;
v___y_2192_ = v___y_2181_;
goto v___jp_2183_;
}
}
}
v___jp_2241_:
{
lean_object* v___x_2249_; 
v___x_2249_ = l_Lean_Syntax_getTailPos_x3f(v___y_2245_, v___y_2246_);
lean_dec(v___y_2245_);
if (!lean_is_scalar(v___x_2249_))
{
lean_object* v_val_2250_; 
v_val_2250_ = lean_ctor_get(v___x_2249_, 0);
lean_inc(v_val_2250_);
lean_dec_ref_known(v___x_2249_, 1);
v___y_2221_ = v___y_2242_;
v___y_2222_ = v___y_2244_;
v___y_2223_ = v___y_2243_;
v___y_2224_ = v___y_2248_;
v___y_2225_ = v___y_2246_;
v___y_2226_ = v___y_2244_;
v___y_2227_ = v___y_2247_;
v___y_2228_ = v_val_2250_;
goto v___jp_2220_;
}
else
{
lean_inc(v___y_2248_);
v___y_2221_ = v___y_2242_;
v___y_2222_ = v___y_2244_;
v___y_2223_ = v___y_2243_;
v___y_2224_ = v___y_2248_;
v___y_2225_ = v___y_2246_;
v___y_2226_ = v___y_2244_;
v___y_2227_ = v___y_2247_;
v___y_2228_ = v___y_2248_;
goto v___jp_2220_;
}
}
v___jp_2251_:
{
lean_object* v_toCold_2254_; lean_object* v_ref_2255_; uint8_t v_suppressElabErrors_2256_; lean_object* v___x_2257_; lean_object* v___f_2258_; lean_object* v_ref_2259_; lean_object* v___x_2260_; 
v_toCold_2254_ = lean_ctor_get(v___y_2180_, 0);
v_ref_2255_ = lean_ctor_get(v___y_2180_, 2);
v_suppressElabErrors_2256_ = lean_ctor_get_uint8(v___y_2180_, sizeof(void*)*3 + 2);
v___x_2257_ = lean_box(v_suppressElabErrors_2256_);
v___f_2258_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___lam__0___boxed), 2, 1);
lean_closure_set(v___f_2258_, 0, v___x_2257_);
v_ref_2259_ = l_Lean_replaceRef(v_ref_2174_, v_ref_2255_);
v___x_2260_ = l_Lean_Syntax_getPos_x3f(v_ref_2259_, v___y_2252_);
if (!lean_is_scalar(v___x_2260_))
{
lean_object* v_val_2262_; 
v_val_2262_ = lean_ctor_get(v___x_2260_, 0);
lean_inc(v_val_2262_);
lean_dec_ref_known(v___x_2260_, 1);
v___y_2242_ = v___f_2258_;
v___y_2243_ = v_suppressElabErrors_2256_;
v___y_2244_ = v_toCold_2254_;
v___y_2245_ = v_ref_2259_;
v___y_2246_ = v___y_2252_;
v___y_2247_ = v___y_2253_;
v___y_2248_ = v_val_2262_;
goto v___jp_2241_;
}
else
{
lean_object* v___x_2261_; 
v___x_2261_ = lean_unsigned_to_nat(0u);
v___y_2242_ = v___f_2258_;
v___y_2243_ = v_suppressElabErrors_2256_;
v___y_2244_ = v_toCold_2254_;
v___y_2245_ = v_ref_2259_;
v___y_2246_ = v___y_2252_;
v___y_2247_ = v___y_2253_;
v___y_2248_ = v___x_2261_;
goto v___jp_2241_;
}
}
v___jp_2264_:
{
uint8_t v___x_2266_; uint8_t v___x_2267_; 
v___x_2266_ = 1;
v___x_2267_ = l_Lean_instBEqMessageSeverity_beq(v_severity_2176_, v___x_2266_);
if (v___x_2267_ == 0)
{
v___y_2252_ = v___y_2265_;
v___y_2253_ = v_severity_2176_;
goto v___jp_2251_;
}
else
{
lean_object* v___x_2268_; lean_object* v___x_2269_; uint8_t v___x_2270_; 
v___x_2268_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2180_);
v___x_2269_ = l_Lean_warningAsError;
v___x_2270_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6_spec__10(v___x_2268_, v___x_2269_);
lean_dec_ref(v___x_2268_);
if (v___x_2270_ == 0)
{
v___y_2252_ = v___y_2265_;
v___y_2253_ = v_severity_2176_;
goto v___jp_2251_;
}
else
{
v___y_2252_ = v___y_2265_;
v___y_2253_ = v___x_2263_;
goto v___jp_2251_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6___boxed(lean_object* v_ref_2275_, lean_object* v_msgData_2276_, lean_object* v_severity_2277_, lean_object* v_isSilent_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_){
_start:
{
uint8_t v_severity_boxed_2284_; uint8_t v_isSilent_boxed_2285_; lean_object* v_res_2286_; 
v_severity_boxed_2284_ = lean_unbox(v_severity_2277_);
v_isSilent_boxed_2285_ = lean_unbox(v_isSilent_2278_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6(v_ref_2275_, v_msgData_2276_, v_severity_boxed_2284_, v_isSilent_boxed_2285_, v___y_2279_, v___y_2280_, v___y_2281_, v___y_2282_);
v_res_2286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2286_, 0, _res.v0);
}
lean_dec(v___y_2282_);
lean_dec_ref(v___y_2281_);
lean_dec(v___y_2280_);
lean_dec_ref(v___y_2279_);
lean_dec(v_ref_2275_);
return v_res_2286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5(lean_object* v_msgData_2287_, uint8_t v_severity_2288_, uint8_t v_isSilent_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_, lean_object* v___y_2293_){
_start:
{
lean_object* v_ref_2295_; 
v_ref_2295_ = lean_ctor_get(v___y_2292_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5_spec__6(v_ref_2295_, v_msgData_2287_, v_severity_2288_, v_isSilent_2289_, v___y_2290_, v___y_2291_, v___y_2292_, v___y_2293_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5___boxed(lean_object* v_msgData_2298_, lean_object* v_severity_2299_, lean_object* v_isSilent_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
uint8_t v_severity_boxed_2306_; uint8_t v_isSilent_boxed_2307_; lean_object* v_res_2308_; 
v_severity_boxed_2306_ = lean_unbox(v_severity_2299_);
v_isSilent_boxed_2307_ = lean_unbox(v_isSilent_2300_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5(v_msgData_2298_, v_severity_boxed_2306_, v_isSilent_boxed_2307_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v_res_2308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2308_, 0, _res.v0);
}
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
return v_res_2308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2(lean_object* v_msgData_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_){
_start:
{
uint8_t v___x_2315_; uint8_t v___x_2316_; 
v___x_2315_ = 2;
v___x_2316_ = 0;
return l_Lean_log___at___00Lean_logError___at___00Lean_inferDefEqAttr_spec__2_spec__5(v_msgData_2309_, v___x_2315_, v___x_2316_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_);
}
}
LEAN_EXPORT lean_object* l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2___boxed(lean_object* v_msgData_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_){
_start:
{
lean_object* v_res_2325_; 
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2(v_msgData_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_);
v_res_2325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2325_, 0, _res.v0);
}
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
return v_res_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0(lean_object* v___y_2326_, uint8_t v_isExporting_2327_, lean_object* v___x_2328_, lean_object* v___y_2329_, lean_object* v___x_2330_, lean_object* v_a_x3f_2331_){
_start:
{
lean_object* v___x_2333_; lean_object* v_env_2334_; lean_object* v_nextMacroScope_2335_; lean_object* v_ngen_2336_; lean_object* v_auxDeclNGen_2337_; lean_object* v_traceState_2338_; lean_object* v_recordedDeps_2339_; lean_object* v_messages_2340_; lean_object* v_infoState_2341_; lean_object* v_snapshotTasks_2342_; lean_object* v___x_2344_; uint8_t v_isShared_2345_; uint8_t v_isSharedCheck_2367_; 
v___x_2333_ = lean_st_ref_take(v___y_2326_);
v_env_2334_ = lean_ctor_get(v___x_2333_, 0);
v_nextMacroScope_2335_ = lean_ctor_get(v___x_2333_, 1);
v_ngen_2336_ = lean_ctor_get(v___x_2333_, 2);
v_auxDeclNGen_2337_ = lean_ctor_get(v___x_2333_, 3);
v_traceState_2338_ = lean_ctor_get(v___x_2333_, 4);
v_recordedDeps_2339_ = lean_ctor_get(v___x_2333_, 6);
v_messages_2340_ = lean_ctor_get(v___x_2333_, 7);
v_infoState_2341_ = lean_ctor_get(v___x_2333_, 8);
v_snapshotTasks_2342_ = lean_ctor_get(v___x_2333_, 9);
v_isSharedCheck_2367_ = !lean_is_exclusive(v___x_2333_);
if (v_isSharedCheck_2367_ == 0)
{
lean_object* v_unused_2368_; 
v_unused_2368_ = lean_ctor_get(v___x_2333_, 5);
lean_dec(v_unused_2368_);
v___x_2344_ = v___x_2333_;
v_isShared_2345_ = v_isSharedCheck_2367_;
goto v_resetjp_2343_;
}
else
{
lean_inc(v_snapshotTasks_2342_);
lean_inc(v_infoState_2341_);
lean_inc(v_messages_2340_);
lean_inc(v_recordedDeps_2339_);
lean_inc(v_traceState_2338_);
lean_inc(v_auxDeclNGen_2337_);
lean_inc(v_ngen_2336_);
lean_inc(v_nextMacroScope_2335_);
lean_inc(v_env_2334_);
lean_dec(v___x_2333_);
v___x_2344_ = lean_box(0);
v_isShared_2345_ = v_isSharedCheck_2367_;
goto v_resetjp_2343_;
}
v_resetjp_2343_:
{
lean_object* v___x_2346_; lean_object* v___x_2348_; 
v___x_2346_ = l_Lean_Environment_setExporting(v_env_2334_, v_isExporting_2327_);
if (v_isShared_2345_ == 0)
{
lean_ctor_set(v___x_2344_, 5, v___x_2328_);
lean_ctor_set(v___x_2344_, 0, v___x_2346_);
v___x_2348_ = v___x_2344_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2366_; 
v_reuseFailAlloc_2366_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2366_, 0, v___x_2346_);
lean_ctor_set(v_reuseFailAlloc_2366_, 1, v_nextMacroScope_2335_);
lean_ctor_set(v_reuseFailAlloc_2366_, 2, v_ngen_2336_);
lean_ctor_set(v_reuseFailAlloc_2366_, 3, v_auxDeclNGen_2337_);
lean_ctor_set(v_reuseFailAlloc_2366_, 4, v_traceState_2338_);
lean_ctor_set(v_reuseFailAlloc_2366_, 5, v___x_2328_);
lean_ctor_set(v_reuseFailAlloc_2366_, 6, v_recordedDeps_2339_);
lean_ctor_set(v_reuseFailAlloc_2366_, 7, v_messages_2340_);
lean_ctor_set(v_reuseFailAlloc_2366_, 8, v_infoState_2341_);
lean_ctor_set(v_reuseFailAlloc_2366_, 9, v_snapshotTasks_2342_);
v___x_2348_ = v_reuseFailAlloc_2366_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; lean_object* v_mctx_2351_; lean_object* v_zetaDeltaFVarIds_2352_; lean_object* v_postponed_2353_; lean_object* v_diag_2354_; lean_object* v___x_2356_; uint8_t v_isShared_2357_; uint8_t v_isSharedCheck_2364_; 
v___x_2349_ = lean_st_ref_put(v___y_2326_, v___x_2348_);
v___x_2350_ = lean_st_ref_take(v___y_2329_);
v_mctx_2351_ = lean_ctor_get(v___x_2350_, 0);
v_zetaDeltaFVarIds_2352_ = lean_ctor_get(v___x_2350_, 2);
v_postponed_2353_ = lean_ctor_get(v___x_2350_, 3);
v_diag_2354_ = lean_ctor_get(v___x_2350_, 4);
v_isSharedCheck_2364_ = !lean_is_exclusive(v___x_2350_);
if (v_isSharedCheck_2364_ == 0)
{
lean_object* v_unused_2365_; 
v_unused_2365_ = lean_ctor_get(v___x_2350_, 1);
lean_dec(v_unused_2365_);
v___x_2356_ = v___x_2350_;
v_isShared_2357_ = v_isSharedCheck_2364_;
goto v_resetjp_2355_;
}
else
{
lean_inc(v_diag_2354_);
lean_inc(v_postponed_2353_);
lean_inc(v_zetaDeltaFVarIds_2352_);
lean_inc(v_mctx_2351_);
lean_dec(v___x_2350_);
v___x_2356_ = lean_box(0);
v_isShared_2357_ = v_isSharedCheck_2364_;
goto v_resetjp_2355_;
}
v_resetjp_2355_:
{
lean_object* v___x_2358_; lean_object* v___x_2360_; 
v___x_2358_ = lean_box(0);
if (v_isShared_2357_ == 0)
{
lean_ctor_set(v___x_2356_, 1, v___x_2330_);
v___x_2360_ = v___x_2356_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v_mctx_2351_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v___x_2330_);
lean_ctor_set(v_reuseFailAlloc_2363_, 2, v_zetaDeltaFVarIds_2352_);
lean_ctor_set(v_reuseFailAlloc_2363_, 3, v_postponed_2353_);
lean_ctor_set(v_reuseFailAlloc_2363_, 4, v_diag_2354_);
v___x_2360_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
lean_object* v___x_2361_; uint8_t v_tag_2362_; 
v___x_2361_ = lean_st_ref_put(v___y_2329_, v___x_2360_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v___x_2358_, v_tag_2362_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0___boxed(lean_object* v___y_2369_, lean_object* v_isExporting_2370_, lean_object* v___x_2371_, lean_object* v___y_2372_, lean_object* v___x_2373_, lean_object* v_a_x3f_2374_, lean_object* v___y_2375_){
_start:
{
uint8_t v_isExporting_boxed_2376_; lean_object* v_res_2377_; 
v_isExporting_boxed_2376_ = lean_unbox(v_isExporting_2370_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0(v___y_2369_, v_isExporting_boxed_2376_, v___x_2371_, v___y_2372_, v___x_2373_, v_a_x3f_2374_);
v_res_2377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2377_, 0, _res.v0);
}
lean_dec(v_a_x3f_2374_);
lean_dec(v___y_2372_);
lean_dec(v___y_2369_);
return v_res_2377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg(lean_object* v_declName_2378_, uint8_t v_isExporting_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_){
_start:
{
lean_object* v___x_2384_; lean_object* v_env_2385_; lean_object* v___x_2386_; uint8_t v_isModule_2387_; 
v___x_2384_ = lean_st_ref_get(v___y_2382_);
v_env_2385_ = lean_ctor_get(v___x_2384_, 0);
lean_inc_ref(v_env_2385_);
lean_dec(v___x_2384_);
v___x_2386_ = l_Lean_Environment_header(v_env_2385_);
v_isModule_2387_ = lean_ctor_get_uint8(v___x_2386_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2386_);
if (v_isModule_2387_ == 0)
{
lean_dec_ref(v_env_2385_);
return l_Lean_validateDefEqAttr(v_declName_2378_, v___y_2381_, v___y_2382_);
}
else
{
uint8_t v_isExporting_2390_; 
v_isExporting_2390_ = lean_ctor_get_uint8(v_env_2385_, sizeof(void*)*13);
lean_dec_ref(v_env_2385_);
if (v_isExporting_2379_ == 0)
{
if (v_isExporting_2390_ == 0)
{
return l_Lean_validateDefEqAttr(v_declName_2378_, v___y_2381_, v___y_2382_);
}
else
{
goto v___jp_2391_;
}
}
else
{
if (v_isExporting_2390_ == 0)
{
goto v___jp_2391_;
}
else
{
return l_Lean_validateDefEqAttr(v_declName_2378_, v___y_2381_, v___y_2382_);
}
}
v___jp_2391_:
{
lean_object* v___x_2392_; lean_object* v_env_2393_; lean_object* v_nextMacroScope_2394_; lean_object* v_ngen_2395_; lean_object* v_auxDeclNGen_2396_; lean_object* v_traceState_2397_; lean_object* v_recordedDeps_2398_; lean_object* v_messages_2399_; lean_object* v_infoState_2400_; lean_object* v_snapshotTasks_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2436_; 
v___x_2392_ = lean_st_ref_take(v___y_2382_);
v_env_2393_ = lean_ctor_get(v___x_2392_, 0);
v_nextMacroScope_2394_ = lean_ctor_get(v___x_2392_, 1);
v_ngen_2395_ = lean_ctor_get(v___x_2392_, 2);
v_auxDeclNGen_2396_ = lean_ctor_get(v___x_2392_, 3);
v_traceState_2397_ = lean_ctor_get(v___x_2392_, 4);
v_recordedDeps_2398_ = lean_ctor_get(v___x_2392_, 6);
v_messages_2399_ = lean_ctor_get(v___x_2392_, 7);
v_infoState_2400_ = lean_ctor_get(v___x_2392_, 8);
v_snapshotTasks_2401_ = lean_ctor_get(v___x_2392_, 9);
v_isSharedCheck_2436_ = !lean_is_exclusive(v___x_2392_);
if (v_isSharedCheck_2436_ == 0)
{
lean_object* v_unused_2437_; 
v_unused_2437_ = lean_ctor_get(v___x_2392_, 5);
lean_dec(v_unused_2437_);
v___x_2403_ = v___x_2392_;
v_isShared_2404_ = v_isSharedCheck_2436_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_snapshotTasks_2401_);
lean_inc(v_infoState_2400_);
lean_inc(v_messages_2399_);
lean_inc(v_recordedDeps_2398_);
lean_inc(v_traceState_2397_);
lean_inc(v_auxDeclNGen_2396_);
lean_inc(v_ngen_2395_);
lean_inc(v_nextMacroScope_2394_);
lean_inc(v_env_2393_);
lean_dec(v___x_2392_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2436_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
v___x_2405_ = l_Lean_Environment_setExporting(v_env_2393_, v_isExporting_2379_);
v___x_2406_ = lean_obj_once(&l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2, &l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2_once, _init_l___private_Lean_DefEqAttrib_0__Lean_isDefEqCareful___closed__2);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 5, v___x_2406_);
lean_ctor_set(v___x_2403_, 0, v___x_2405_);
v___x_2408_ = v___x_2403_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2435_; 
v_reuseFailAlloc_2435_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2435_, 0, v___x_2405_);
lean_ctor_set(v_reuseFailAlloc_2435_, 1, v_nextMacroScope_2394_);
lean_ctor_set(v_reuseFailAlloc_2435_, 2, v_ngen_2395_);
lean_ctor_set(v_reuseFailAlloc_2435_, 3, v_auxDeclNGen_2396_);
lean_ctor_set(v_reuseFailAlloc_2435_, 4, v_traceState_2397_);
lean_ctor_set(v_reuseFailAlloc_2435_, 5, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2435_, 6, v_recordedDeps_2398_);
lean_ctor_set(v_reuseFailAlloc_2435_, 7, v_messages_2399_);
lean_ctor_set(v_reuseFailAlloc_2435_, 8, v_infoState_2400_);
lean_ctor_set(v_reuseFailAlloc_2435_, 9, v_snapshotTasks_2401_);
v___x_2408_ = v_reuseFailAlloc_2435_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v_mctx_2411_; lean_object* v_zetaDeltaFVarIds_2412_; lean_object* v_postponed_2413_; lean_object* v_diag_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2433_; 
v___x_2409_ = lean_st_ref_put(v___y_2382_, v___x_2408_);
v___x_2410_ = lean_st_ref_take(v___y_2380_);
v_mctx_2411_ = lean_ctor_get(v___x_2410_, 0);
v_zetaDeltaFVarIds_2412_ = lean_ctor_get(v___x_2410_, 2);
v_postponed_2413_ = lean_ctor_get(v___x_2410_, 3);
v_diag_2414_ = lean_ctor_get(v___x_2410_, 4);
v_isSharedCheck_2433_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2433_ == 0)
{
lean_object* v_unused_2434_; 
v_unused_2434_ = lean_ctor_get(v___x_2410_, 1);
lean_dec(v_unused_2434_);
v___x_2416_ = v___x_2410_;
v_isShared_2417_ = v_isSharedCheck_2433_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_diag_2414_);
lean_inc(v_postponed_2413_);
lean_inc(v_zetaDeltaFVarIds_2412_);
lean_inc(v_mctx_2411_);
lean_dec(v___x_2410_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2433_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2418_; lean_object* v___x_2420_; 
v___x_2418_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4, &l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___redArg___closed__4);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 1, v___x_2418_);
v___x_2420_ = v___x_2416_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2432_; 
v_reuseFailAlloc_2432_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2432_, 0, v_mctx_2411_);
lean_ctor_set(v_reuseFailAlloc_2432_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2432_, 2, v_zetaDeltaFVarIds_2412_);
lean_ctor_set(v_reuseFailAlloc_2432_, 3, v_postponed_2413_);
lean_ctor_set(v_reuseFailAlloc_2432_, 4, v_diag_2414_);
v___x_2420_ = v_reuseFailAlloc_2432_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
lean_object* v___x_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v___x_2421_ = lean_st_ref_put(v___y_2380_, v___x_2420_);
{
struct lean_results_1 _res = l_Lean_validateDefEqAttr(v_declName_2378_, v___y_2381_, v___y_2382_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
if (v___y_2423_ == 0)
{
lean_object* v___x_2424_; lean_object* v___y_2425_; uint8_t v___y_2426_; uint8_t v_tag_2427_; 
lean_inc(v___y_2422_);
v___x_2424_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2424_, 0, v___y_2422_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0(v___y_2382_, v_isExporting_2390_, v___x_2406_, v___y_2380_, v___x_2418_, v___x_2424_);
v___y_2425_ = _res.v0;
v___y_2426_ = _res.v1;
}
lean_dec_ref_known(v___x_2424_, 1);
lean_dec(v___y_2425_);
v_tag_2427_ = 0;
struct lean_results_1 _res = {v___y_2422_, v_tag_2427_};
return _res;
}
else
{
lean_object* v___x_2428_; lean_object* v___y_2429_; uint8_t v___y_2430_; uint8_t v_tag_2431_; 
v___x_2428_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___lam__0(v___y_2382_, v_isExporting_2390_, v___x_2406_, v___y_2380_, v___x_2418_, v___x_2428_);
v___y_2429_ = _res.v0;
v___y_2430_ = _res.v1;
}
lean_dec(v___y_2429_);
v_tag_2431_ = 1;
struct lean_results_1 _res = {v___y_2422_, v_tag_2431_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg___boxed(lean_object* v_declName_2442_, lean_object* v_isExporting_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
uint8_t v_isExporting_boxed_2448_; lean_object* v_res_2449_; 
v_isExporting_boxed_2448_ = lean_unbox(v_isExporting_2443_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg(v_declName_2442_, v_isExporting_boxed_2448_, v___y_2444_, v___y_2445_, v___y_2446_);
v_res_2449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2449_, 0, _res.v0);
}
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
return v_res_2449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7(lean_object* v_declName_2450_, uint8_t v_isExporting_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg(v_declName_2450_, v_isExporting_2451_, v___y_2453_, v___y_2454_, v___y_2455_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___boxed(lean_object* v_declName_2459_, lean_object* v_isExporting_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
uint8_t v_isExporting_boxed_2466_; lean_object* v_res_2467_; 
v_isExporting_boxed_2466_ = lean_unbox(v_isExporting_2460_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7(v_declName_2459_, v_isExporting_boxed_2466_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_);
v_res_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2467_, 0, _res.v0);
}
lean_dec(v___y_2464_);
lean_dec_ref(v___y_2463_);
lean_dec(v___y_2462_);
lean_dec_ref(v___y_2461_);
return v_res_2467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr___lam__0(lean_object* v_lhs_2468_, lean_object* v_rhs_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_){
_start:
{
lean_object* v___y_2476_; lean_object* v___x_2481_; uint8_t v_transparency_2482_; uint8_t v___x_2483_; uint8_t v___x_2484_; 
v___x_2481_ = l_Lean_Meta_Context_config(v___y_2470_);
v_transparency_2482_ = lean_ctor_get_uint8(v___x_2481_, 9);
lean_dec_ref(v___x_2481_);
v___x_2483_ = 5;
v___x_2484_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2482_, v___x_2483_);
if (v___x_2484_ == 0)
{
lean_object* v_keyedConfig_2485_; uint8_t v_trackZetaDelta_2486_; lean_object* v_zetaDeltaSet_2487_; lean_object* v_lctx_2488_; lean_object* v_localInstances_2489_; lean_object* v_defEqCtx_x3f_2490_; lean_object* v_synthPendingDepth_2491_; lean_object* v_customCanUnfoldPredicate_x3f_2492_; uint8_t v_univApprox_2493_; uint8_t v_inTypeClassResolution_2494_; uint8_t v_cacheInferType_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; lean_object* v___x_2498_; 
v_keyedConfig_2485_ = lean_ctor_get(v___y_2470_, 0);
v_trackZetaDelta_2486_ = lean_ctor_get_uint8(v___y_2470_, sizeof(void*)*7);
v_zetaDeltaSet_2487_ = lean_ctor_get(v___y_2470_, 1);
v_lctx_2488_ = lean_ctor_get(v___y_2470_, 2);
v_localInstances_2489_ = lean_ctor_get(v___y_2470_, 3);
v_defEqCtx_x3f_2490_ = lean_ctor_get(v___y_2470_, 4);
v_synthPendingDepth_2491_ = lean_ctor_get(v___y_2470_, 5);
v_customCanUnfoldPredicate_x3f_2492_ = lean_ctor_get(v___y_2470_, 6);
v_univApprox_2493_ = lean_ctor_get_uint8(v___y_2470_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2494_ = lean_ctor_get_uint8(v___y_2470_, sizeof(void*)*7 + 2);
v_cacheInferType_2495_ = lean_ctor_get_uint8(v___y_2470_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2485_);
v___x_2496_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2483_, v_keyedConfig_2485_);
lean_inc(v_customCanUnfoldPredicate_x3f_2492_);
lean_inc(v_synthPendingDepth_2491_);
lean_inc(v_defEqCtx_x3f_2490_);
lean_inc_ref(v_localInstances_2489_);
lean_inc_ref(v_lctx_2488_);
lean_inc(v_zetaDeltaSet_2487_);
v___x_2497_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2497_, 0, v___x_2496_);
lean_ctor_set(v___x_2497_, 1, v_zetaDeltaSet_2487_);
lean_ctor_set(v___x_2497_, 2, v_lctx_2488_);
lean_ctor_set(v___x_2497_, 3, v_localInstances_2489_);
lean_ctor_set(v___x_2497_, 4, v_defEqCtx_x3f_2490_);
lean_ctor_set(v___x_2497_, 5, v_synthPendingDepth_2491_);
lean_ctor_set(v___x_2497_, 6, v_customCanUnfoldPredicate_x3f_2492_);
lean_ctor_set_uint8(v___x_2497_, sizeof(void*)*7, v_trackZetaDelta_2486_);
lean_ctor_set_uint8(v___x_2497_, sizeof(void*)*7 + 1, v_univApprox_2493_);
lean_ctor_set_uint8(v___x_2497_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2494_);
lean_ctor_set_uint8(v___x_2497_, sizeof(void*)*7 + 3, v_cacheInferType_2495_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_lhs_2468_, v_rhs_2469_, v___x_2497_, v___y_2471_, v___y_2472_, v___y_2473_);
v___x_2498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2498_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2497_, 7);
v___y_2476_ = v___x_2498_;
goto v___jp_2475_;
}
else
{
lean_object* v___x_2499_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_lhs_2468_, v_rhs_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_);
v___x_2499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2499_, 0, _res.v0);
}
v___y_2476_ = v___x_2499_;
goto v___jp_2475_;
}
v___jp_2475_:
{
if (lean_ptr_tag(v___y_2476_) == 0)
{
lean_object* v_a_2477_; uint8_t v_tag_2478_; 
v_a_2477_ = lean_ctor_get(v___y_2476_, 0);
lean_inc(v_a_2477_);
lean_dec_ref_known(v___y_2476_, 1);
v_tag_2478_ = 0;
struct lean_results_1 _res = {v_a_2477_, v_tag_2478_};
return _res;
}
else
{
lean_object* v_a_2479_; uint8_t v_tag_2480_; 
v_a_2479_ = lean_ctor_get(v___y_2476_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___y_2476_, 1);
v_tag_2480_ = 1;
struct lean_results_1 _res = {v_a_2479_, v_tag_2480_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___lam__0___boxed(lean_object* v_lhs_2500_, lean_object* v_rhs_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_){
_start:
{
lean_object* v_res_2507_; 
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr___lam__0(v_lhs_2500_, v_rhs_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_);
v_res_2507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2507_, 0, _res.v0);
}
lean_dec(v___y_2505_);
lean_dec_ref(v___y_2504_);
lean_dec(v___y_2503_);
lean_dec_ref(v___y_2502_);
return v_res_2507_;
}
}
static lean_object* _init_l_Lean_inferDefEqAttr___lam__1___closed__1(void){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = ((lean_object*)(l_Lean_inferDefEqAttr___lam__1___closed__0));
v___x_2510_ = l_Lean_stringToMessageData(v___x_2509_);
return v___x_2510_;
}
}
static lean_object* _init_l_Lean_inferDefEqAttr___lam__1___closed__3(void){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = ((lean_object*)(l_Lean_inferDefEqAttr___lam__1___closed__2));
v___x_2513_ = l_Lean_stringToMessageData(v___x_2512_);
return v___x_2513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr___lam__1(lean_object* v_declName_2514_, lean_object* v___f_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_){
_start:
{
lean_object* v___y_2528_; uint8_t v___y_2529_; 
lean_inc(v_declName_2514_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1(v_declName_2514_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2528_ = _res.v0;
v___y_2529_ = _res.v1;
}
if (v___y_2529_ == 0)
{
uint8_t v___x_2530_; lean_object* v___x_2531_; 
v___x_2530_ = 1;
lean_inc(v___y_2528_);
v___x_2531_ = l_Lean_ConstantInfo_value_x3f(v___y_2528_, v___x_2530_);
if (lean_obj_tag(v___x_2531_) == 1)
{
lean_object* v_val_2532_; lean_object* v___x_2533_; lean_object* v___y_2534_; uint8_t v___y_2535_; 
v_val_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_val_2532_);
lean_dec_ref_known(v___x_2531_, 1);
v___x_2533_ = l_Lean_ConstantInfo_type(v___y_2528_);
lean_dec(v___y_2528_);
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_isRflProofCore___redArg(v___x_2533_, v_val_2532_, v___y_2519_);
v___y_2534_ = _res.v0;
v___y_2535_ = _res.v1;
}
if (v___y_2535_ == 0)
{
uint8_t v___x_2536_; 
v___x_2536_ = lean_unbox(v___y_2534_);
if (v___x_2536_ == 0)
{
lean_dec(v___y_2534_);
lean_dec_ref(v___x_2533_);
lean_dec_ref(v___f_2515_);
lean_dec(v_declName_2514_);
goto v___jp_2525_;
}
else
{
lean_object* v___y_2537_; uint8_t v___y_2538_; 
{
struct lean_results_1 _res = l___private_Lean_DefEqAttrib_0__Lean_withEqLhsRhs___redArg(v___x_2533_, v___f_2515_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2537_ = _res.v0;
v___y_2538_ = _res.v1;
}
if (v___y_2538_ == 0)
{
uint8_t v___y_2545_; uint8_t v___x_2561_; 
v___x_2561_ = l_Lean_isPrivateName(v_declName_2514_);
if (v___x_2561_ == 0)
{
uint8_t v___x_2562_; 
v___x_2562_ = lean_unbox(v___y_2534_);
lean_dec(v___y_2534_);
v___y_2545_ = v___x_2562_;
goto v___jp_2544_;
}
else
{
uint8_t v___x_2563_; 
lean_dec(v___y_2534_);
v___x_2563_ = 0;
v___y_2545_ = v___x_2563_;
goto v___jp_2544_;
}
v___jp_2539_:
{
uint8_t v___x_2540_; 
v___x_2540_ = lean_unbox(v___y_2537_);
lean_dec(v___y_2537_);
if (v___x_2540_ == 0)
{
goto v___jp_2521_;
}
else
{
lean_object* v___x_2541_; lean_object* v___y_2542_; uint8_t v___y_2543_; 
v___x_2541_ = l_Lean_defeqAttr;
lean_inc(v_declName_2514_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0(v___x_2541_, v_declName_2514_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
lean_dec(v___y_2542_);
goto v___jp_2521_;
}
else
{
lean_dec(v_declName_2514_);
struct lean_results_1 _res = {v___y_2542_, v___y_2543_};
return _res;
}
}
}
v___jp_2544_:
{
lean_object* v___y_2546_; uint8_t v___y_2547_; 
lean_inc(v_declName_2514_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0_spec__0___at___00Lean_inferDefEqAttr_spec__7___redArg(v_declName_2514_, v___y_2545_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2546_ = _res.v0;
v___y_2547_ = _res.v1;
}
if (v___y_2547_ == 0)
{
lean_dec(v___y_2546_);
goto v___jp_2539_;
}
else
{
uint8_t v___x_2548_; 
v___x_2548_ = l_Lean_Exception_isInterrupt(v___y_2546_);
if (v___x_2548_ == 0)
{
uint8_t v___x_2549_; 
lean_inc(v___y_2546_);
v___x_2549_ = l_Lean_Exception_isRuntime(v___y_2546_);
if (v___x_2549_ == 0)
{
uint8_t v___x_2550_; 
v___x_2550_ = lean_unbox(v___y_2537_);
if (v___x_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___y_2559_; uint8_t v___y_2560_; 
v___x_2551_ = lean_obj_once(&l_Lean_inferDefEqAttr___lam__1___closed__1, &l_Lean_inferDefEqAttr___lam__1___closed__1_once, _init_l_Lean_inferDefEqAttr___lam__1___closed__1);
lean_inc(v_declName_2514_);
v___x_2552_ = l_Lean_MessageData_ofName(v_declName_2514_);
v___x_2553_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2553_, 0, v___x_2551_);
lean_ctor_set(v___x_2553_, 1, v___x_2552_);
v___x_2554_ = lean_obj_once(&l_Lean_inferDefEqAttr___lam__1___closed__3, &l_Lean_inferDefEqAttr___lam__1___closed__3_once, _init_l_Lean_inferDefEqAttr___lam__1___closed__3);
v___x_2555_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2555_, 0, v___x_2553_);
lean_ctor_set(v___x_2555_, 1, v___x_2554_);
v___x_2556_ = l_Lean_Exception_toMessageData(v___y_2546_);
lean_dec(v___y_2546_);
v___x_2557_ = l_Lean_indentD(v___x_2556_);
v___x_2558_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2558_, 0, v___x_2555_);
lean_ctor_set(v___x_2558_, 1, v___x_2557_);
{
struct lean_results_1 _res = l_Lean_logError___at___00Lean_inferDefEqAttr_spec__2(v___x_2558_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
v___y_2559_ = _res.v0;
v___y_2560_ = _res.v1;
}
if (v___y_2560_ == 0)
{
lean_dec(v___y_2559_);
goto v___jp_2539_;
}
else
{
lean_dec(v___y_2537_);
lean_dec(v_declName_2514_);
struct lean_results_1 _res = {v___y_2559_, v___y_2560_};
return _res;
}
}
else
{
lean_dec(v___y_2546_);
goto v___jp_2539_;
}
}
else
{
lean_dec(v___y_2537_);
lean_dec(v_declName_2514_);
struct lean_results_1 _res = {v___y_2546_, v___y_2547_};
return _res;
}
}
else
{
lean_dec(v___y_2537_);
lean_dec(v_declName_2514_);
struct lean_results_1 _res = {v___y_2546_, v___y_2547_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2564_; 
lean_dec(v___y_2534_);
lean_dec(v_declName_2514_);
v_tag_2564_ = 1;
struct lean_results_1 _res = {v___y_2537_, v_tag_2564_};
return _res;
}
}
}
else
{
uint8_t v_tag_2565_; 
lean_dec_ref(v___x_2533_);
lean_dec_ref(v___f_2515_);
lean_dec(v_declName_2514_);
v_tag_2565_ = 1;
struct lean_results_1 _res = {v___y_2534_, v_tag_2565_};
return _res;
}
}
else
{
lean_dec(v___x_2531_);
lean_dec(v___y_2528_);
lean_dec_ref(v___f_2515_);
lean_dec(v_declName_2514_);
goto v___jp_2525_;
}
}
else
{
uint8_t v_tag_2566_; 
lean_dec_ref(v___f_2515_);
lean_dec(v_declName_2514_);
v_tag_2566_ = 1;
struct lean_results_1 _res = {v___y_2528_, v_tag_2566_};
return _res;
}
v___jp_2521_:
{
lean_object* v___x_2522_; 
v___x_2522_ = l_Lean_backwardDefeqAttr;
return l_Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0(v___x_2522_, v_declName_2514_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_);
}
v___jp_2525_:
{
lean_object* v___x_2526_; uint8_t v_tag_2527_; 
v___x_2526_ = lean_box(0);
v_tag_2527_ = 0;
struct lean_results_1 _res = {v___x_2526_, v_tag_2527_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___lam__1___boxed(lean_object* v_declName_2567_, lean_object* v___f_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
lean_object* v_res_2574_; 
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr___lam__1(v_declName_2567_, v___f_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
v_res_2574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2574_, 0, _res.v0);
}
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec(v___y_2570_);
lean_dec_ref(v___y_2569_);
return v_res_2574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_inferDefEqAttr(lean_object* v_declName_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_){
_start:
{
lean_object* v___f_2582_; lean_object* v___f_2583_; uint8_t v___x_2584_; 
v___f_2582_ = ((lean_object*)(l_Lean_inferDefEqAttr___closed__0));
v___f_2583_ = lean_alloc_closure((void*)(l_Lean_inferDefEqAttr___lam__1___boxed), 7, 2);
lean_closure_set(v___f_2583_, 0, v_declName_2576_);
lean_closure_set(v___f_2583_, 1, v___f_2582_);
v___x_2584_ = 1;
return l_Lean_withoutExporting___at___00Lean_validateDefEqAttr_spec__0___redArg(v___f_2583_, v___x_2584_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
}
}
LEAN_EXPORT lean_object* l_Lean_inferDefEqAttr___boxed(lean_object* v_declName_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_){
_start:
{
lean_object* v_res_2593_; 
{
struct lean_results_1 _res = l_Lean_inferDefEqAttr(v_declName_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_);
v_res_2593_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2593_, 0, _res.v0);
}
lean_dec(v_a_2591_);
lean_dec_ref(v_a_2590_);
lean_dec(v_a_2589_);
lean_dec_ref(v_a_2588_);
return v_res_2593_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0(lean_object* v_00_u03b1_2594_, lean_object* v_attrName_2595_, lean_object* v_declName_2596_, lean_object* v_asyncPrefix_x3f_2597_, lean_object* v___y_2598_, lean_object* v___y_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___redArg(v_attrName_2595_, v_declName_2596_, v_asyncPrefix_x3f_2597_, v___y_2598_, v___y_2599_, v___y_2600_, v___y_2601_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2605_, lean_object* v_attrName_2606_, lean_object* v_declName_2607_, lean_object* v_asyncPrefix_x3f_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v_res_2614_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__0(v_00_u03b1_2605_, v_attrName_2606_, v_declName_2607_, v_asyncPrefix_x3f_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
v_res_2614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2614_, 0, _res.v0);
}
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
return v_res_2614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1(lean_object* v_00_u03b1_2615_, lean_object* v_attrName_2616_, lean_object* v_declName_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___redArg(v_attrName_2616_, v_declName_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2625_, lean_object* v_attrName_2626_, lean_object* v_declName_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
_start:
{
lean_object* v_res_2633_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00Lean_inferDefEqAttr_spec__0_spec__1(v_00_u03b1_2625_, v_attrName_2626_, v_declName_2627_, v___y_2628_, v___y_2629_, v___y_2630_, v___y_2631_);
v_res_2633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2633_, 0, _res.v0);
}
lean_dec(v___y_2631_);
lean_dec_ref(v___y_2630_);
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
return v_res_2633_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3(lean_object* v_00_u03b1_2634_, lean_object* v_constName_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___redArg(v_constName_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3___boxed(lean_object* v_00_u03b1_2643_, lean_object* v_constName_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_){
_start:
{
lean_object* v_res_2650_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3(v_00_u03b1_2643_, v_constName_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_);
v_res_2650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2650_, 0, _res.v0);
}
lean_dec(v___y_2648_);
lean_dec_ref(v___y_2647_);
lean_dec(v___y_2646_);
lean_dec_ref(v___y_2645_);
return v_res_2650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3(lean_object* v_00_u03b1_2651_, lean_object* v_ref_2652_, lean_object* v_constName_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___redArg(v_ref_2652_, v_constName_2653_, v___y_2654_, v___y_2655_, v___y_2656_, v___y_2657_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3___boxed(lean_object* v_00_u03b1_2661_, lean_object* v_ref_2662_, lean_object* v_constName_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
lean_object* v_res_2669_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3(v_00_u03b1_2661_, v_ref_2662_, v_constName_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_);
v_res_2669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2669_, 0, _res.v0);
}
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec(v_ref_2662_);
return v_res_2669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7(lean_object* v_00_u03b1_2670_, lean_object* v_ref_2671_, lean_object* v_msg_2672_, lean_object* v_declHint_2673_, lean_object* v___y_2674_, lean_object* v___y_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___redArg(v_ref_2671_, v_msg_2672_, v_declHint_2673_, v___y_2674_, v___y_2675_, v___y_2676_, v___y_2677_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7___boxed(lean_object* v_00_u03b1_2681_, lean_object* v_ref_2682_, lean_object* v_msg_2683_, lean_object* v_declHint_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_, lean_object* v___y_2689_){
_start:
{
lean_object* v_res_2690_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7(v_00_u03b1_2681_, v_ref_2682_, v_msg_2683_, v_declHint_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
v_res_2690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2690_, 0, _res.v0);
}
lean_dec(v___y_2688_);
lean_dec_ref(v___y_2687_);
lean_dec(v___y_2686_);
lean_dec_ref(v___y_2685_);
lean_dec(v_ref_2682_);
return v_res_2690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12(lean_object* v_msg_2691_, lean_object* v_declHint_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___redArg(v_msg_2691_, v_declHint_2692_, v___y_2696_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12___boxed(lean_object* v_msg_2700_, lean_object* v_declHint_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_, lean_object* v___y_2706_){
_start:
{
lean_object* v_res_2707_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__9_spec__12(v_msg_2700_, v_declHint_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v_res_2707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2707_, 0, _res.v0);
}
lean_dec(v___y_2705_);
lean_dec_ref(v___y_2704_);
lean_dec(v___y_2703_);
lean_dec_ref(v___y_2702_);
return v_res_2707_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10(lean_object* v_00_u03b1_2708_, lean_object* v_ref_2709_, lean_object* v_msg_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___redArg(v_ref_2709_, v_msg_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10___boxed(lean_object* v_00_u03b1_2718_, lean_object* v_ref_2719_, lean_object* v_msg_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_){
_start:
{
lean_object* v_res_2726_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_inferDefEqAttr_spec__1_spec__3_spec__3_spec__7_spec__10(v_00_u03b1_2718_, v_ref_2719_, v_msg_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
v_res_2726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2726_, 0, _res.v0);
}
lean_dec(v___y_2724_);
lean_dec_ref(v___y_2723_);
lean_dec(v___y_2722_);
lean_dec_ref(v___y_2721_);
lean_dec(v_ref_2719_);
return v_res_2726_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_DefEqAttrib(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_4069019935____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_backward_defeqAttrib_useBackward = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_backward_defeqAttrib_useBackward);
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_1921203779____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_backwardDefeqAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_backwardDefeqAttr);
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_backwardDefeqAttr___regBuiltin_Lean_backwardDefeqAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_initFn_00___x40_Lean_DefEqAttrib_585514292____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_defeqAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_defeqAttr);
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_DefEqAttrib_0__Lean_defeqAttr___regBuiltin_Lean_defeqAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_DefEqAttrib(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Check(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_DefEqAttrib(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Check(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_DefEqAttrib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_DefEqAttrib(builtin);
}
#ifdef __cplusplus
}
#endif
