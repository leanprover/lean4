// Lean compiler output
// Module: Lean.Meta.Tactic.BVDecide.Attr
// Imports: public import Lean.Elab.Tactic.Basic public import Lean.Meta.Tactic.Simp public import Std.Tactic.BVDecide.Syntax public import Lean.Meta.Sym.Simp.Theorems import Lean.Elab.ConfigEval import Lean.Meta.Sym.Simp.Attr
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(lean_object*);
lean_object* l_Lean_Elab_ConfigEval_ConfigItem_shift(lean_object*);
uint8_t lean_string_dec_lt(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_evalBoolItem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_getMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_logUnassignedUsingErrorInfos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
uint8_t l_Lean_Expr_hasSorry(lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_withSimpleEvalStx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_Simp_registerSymSimpAttr(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_getAttributeImpl(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_registerSimpAttr(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* l_Lean_Syntax_TSepArray_getElems___redArg(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sat"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(174, 199, 37, 233, 64, 174, 173, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "BVDecide"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 74, 81, 238, 190, 83, 40, 70)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__12_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__12_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__12_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__13_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__12_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(210, 168, 70, 51, 34, 197, 207, 231)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__13_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__13_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__14_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__13_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(83, 157, 105, 18, 233, 221, 67, 73)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__14_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__14_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__15_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__14_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(190, 191, 49, 237, 158, 103, 104, 12)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__15_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__15_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__16_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__15_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(234, 59, 172, 202, 76, 35, 108, 65)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__16_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__16_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__17_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__16_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(191, 65, 70, 188, 24, 122, 189, 32)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__17_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__17_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__18_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__17_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(58, 226, 119, 164, 163, 224, 214, 156)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__18_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__18_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__19_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__19_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__19_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__20_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__18_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__19_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(159, 148, 210, 21, 237, 181, 86, 93)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__20_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__20_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__21_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__21_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__21_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__22_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__20_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__21_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(170, 62, 204, 15, 190, 84, 170, 136)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__22_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__22_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__23_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__22_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(43, 220, 112, 65, 205, 180, 77, 131)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__23_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__23_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__24_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__23_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(163, 15, 70, 14, 244, 111, 57, 40)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__24_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__24_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__25_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__24_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(18, 110, 38, 9, 108, 94, 133, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__25_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__25_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__26_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__25_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 245, 249, 252, 230, 214, 105, 26)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__26_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__26_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__26_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__12_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(51, 2, 60, 20, 173, 28, 105, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__28_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(921759773) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(81, 112, 125, 234, 15, 167, 169, 157)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__28_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__28_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__30_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__28_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(50, 248, 163, 40, 189, 30, 248, 68)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__30_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__30_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__32_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__30_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(94, 126, 52, 95, 240, 88, 70, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__32_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__32_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__33_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__32_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(239, 163, 99, 74, 157, 5, 67, 76)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__33_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__33_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bv"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "uf"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(10, 205, 59, 238, 58, 10, 87, 43)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1024257597) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(147, 129, 108, 56, 55, 49, 14, 107)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(72, 154, 94, 170, 251, 184, 218, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(76, 67, 3, 239, 77, 159, 140, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(117, 32, 14, 232, 66, 168, 32, 57)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "epr"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(98, 19, 168, 128, 92, 3, 227, 120)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instSets"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 41, 106, 94, 234, 34, 111, 146)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(98, 19, 168, 128, 92, 3, 227, 120)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(149, 62, 244, 249, 3, 209, 58, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1687302974) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(222, 71, 229, 80, 150, 192, 54, 171)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(201, 4, 119, 164, 229, 133, 32, 229)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(97, 169, 164, 219, 49, 1, 134, 45)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(60, 21, 117, 199, 48, 224, 39, 225)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "solver"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(187, 159, 50, 22, 96, 145, 4, 16)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(72, 158, 105, 178, 36, 68, 6, 203)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 500, .m_capacity = 500, .m_length = 499, .m_data = "Name of the SAT solver used by Lean.Elab.Tactic.BVDecide tactics.\n\n     1. If this is set to something besides the empty string they will use that binary.\n\n     2. If this is set to the empty string they will check if there is a cadical binary next to theexecuting program. Usually that program is going to be `lean` itself and we do ship a`cadical` next to it.\n\n     3. If that does not succeed try to call `cadical` from PATH. The empty string default indicatesto use the one that ships with Lean."};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(178, 14, 254, 151, 151, 84, 196, 42)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 17, 192, 221, 253, 74, 142, 34)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(241, 175, 205, 20, 182, 132, 223, 210)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_sat_solver;
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "full"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "off"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "simple"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "EprSymBreak"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___boxed, .m_arity = 14, .m_num_fixed = 5, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__1_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__1_value),LEAN_SCALAR_PTR_LITERAL(144, 33, 95, 205, 219, 96, 126, 26)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "counterexample"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "proof"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "SolverMode"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___boxed, .m_arity = 14, .m_num_fixed = 5, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 234, 163, 101, 135, 19, 78, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode;
static lean_once_cell_t l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "BVDecideConfig"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig;
static lean_once_cell_t l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__4_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__7_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8;
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Expression contains `sorry`:"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__9_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "eprSymBreak"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "solverMode"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "structures"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "timeout"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "trimProofs"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(252, 194, 200, 171, 14, 58, 44, 165)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(185, 35, 170, 33, 56, 163, 92, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(138, 62, 200, 17, 191, 250, 20, 68)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(172, 213, 62, 248, 144, 193, 119, 162)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(114, 180, 226, 180, 157, 207, 20, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "fixedInt"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "graphviz"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "maxSteps"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "shortCircuit"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14_value),LEAN_SCALAR_PTR_LITERAL(24, 98, 5, 93, 176, 49, 199, 14)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(57, 132, 100, 173, 170, 111, 204, 102)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(33, 94, 75, 99, 14, 104, 154, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(70, 215, 84, 227, 237, 239, 174, 99)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 82, 96, 72, 87, 175, 161, 122)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "embeddedConstraintSubst"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "enums"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "eprProjections"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "eprRepairStratification"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(62, 20, 54, 114, 248, 214, 92, 109)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22_value),LEAN_SCALAR_PTR_LITERAL(5, 138, 136, 214, 78, 227, 148, 18)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(68, 121, 75, 118, 105, 89, 84, 137)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21_value),LEAN_SCALAR_PTR_LITERAL(100, 69, 255, 25, 239, 243, 175, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20_value),LEAN_SCALAR_PTR_LITERAL(31, 99, 203, 82, 4, 19, 166, 250)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "acNf"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "andFlattening"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "binaryProofs"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "cegarRounds"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "config"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__33 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32_value),LEAN_SCALAR_PTR_LITERAL(92, 54, 212, 79, 173, 215, 145, 42)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31_value),LEAN_SCALAR_PTR_LITERAL(92, 177, 215, 204, 53, 6, 208, 155)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30_value),LEAN_SCALAR_PTR_LITERAL(50, 143, 191, 247, 230, 85, 201, 236)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(229, 227, 134, 102, 248, 164, 241, 21)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value_aux_4),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29_value),LEAN_SCALAR_PTR_LITERAL(209, 218, 38, 182, 3, 205, 122, 14)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "EprConfig"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(161, 230, 229, 85, 182, 144, 182, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 95, 32, 5, 74, 186, 96, 166)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(173, 43, 63, 100, 232, 213, 146, 163)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 102, .m_capacity = 102, .m_length = 101, .m_data = "` cannot be used in a `types` clause, only non-recursive structures and enum inductives are supported"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__0_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "bvTypes"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__1_value),LEAN_SCALAR_PTR_LITERAL(133, 159, 97, 61, 240, 205, 127, 31)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "unexpected `types` clause"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__3 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4;
static const lean_array_object l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__5 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "bv_normalize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(107, 250, 93, 18, 255, 117, 252, 211)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "simp theorems used by bv_normalize"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "bvNormalizeExt"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(178, 14, 254, 151, 151, 84, 196, 42)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(221, 148, 199, 156, 241, 6, 144, 10)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "int_toBitVec_sym"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(213, 183, 198, 233, 28, 225, 9, 44)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName___closed__1_value;
static const lean_string_object l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "int_toBitVec_meta"};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__0 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 102, 155, 59, 8, 117, 187, 135)}};
static const lean_object* l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__1 = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName = (const lean_object*)&l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "sym simp theorems used to convert UIntX/IntX statements into BitVec ones"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "symIntToBitVecExt"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(178, 14, 254, 151, 151, 84, 196, 42)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(1, 93, 154, 6, 69, 19, 79, 116)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_symIntToBitVecExt;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "meta simp theorems used to convert UIntX/IntX statements into BitVec ones"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "metaIntToBitVecExt"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 212, 55, 101, 104, 194, 19, 213)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(178, 14, 254, 151, 151, 84, 196, 42)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(134, 239, 95, 192, 12, 44, 254, 4)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecExt;
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),((lean_object*)(((size_t)(846454893) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(220, 110, 84, 183, 42, 126, 189, 30)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(243, 250, 140, 161, 122, 59, 171, 149)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(51, 247, 90, 34, 175, 78, 129, 61)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(118, 130, 162, 92, 24, 91, 41, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "int_toBitVec"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__6_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(86, 82, 181, 235, 29, 69, 188, 18)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "simp theorems used to convert UIntX/IntX statements into BitVec ones"};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__7_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__9_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__10_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__8_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_83_; uint8_t v___x_84_; lean_object* v___x_85_; 
v___x_83_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_84_ = 0;
v___x_85_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__33_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_83_, v___x_84_, v___x_85_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2____boxed(lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_();
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
return v_res_89_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_unsigned_to_nat(3575118154u);
v___x_96_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_97_ = l_Lean_Name_num___override(v___x_96_, v___x_95_);
return v___x_97_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v___x_98_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_99_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_);
v___x_100_ = l_Lean_Name_str___override(v___x_99_, v___x_98_);
return v___x_100_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_102_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_);
v___x_103_ = l_Lean_Name_str___override(v___x_102_, v___x_101_);
return v___x_103_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; 
v___x_104_ = lean_unsigned_to_nat(2u);
v___x_105_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_);
v___x_106_ = l_Lean_Name_num___override(v___x_105_, v___x_104_);
return v___x_106_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_108_; uint8_t v___x_109_; lean_object* v___x_110_; 
v___x_108_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_));
v___x_109_ = 0;
v___x_110_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_108_, v___x_109_, v___x_110_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2____boxed(lean_object* v_a_113_){
_start:
{
lean_object* v_res_114_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2_();
v_res_114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_114_, 0, _res.v0);
}
return v_res_114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_134_; uint8_t v___x_135_; lean_object* v___x_136_; 
v___x_134_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_));
v___x_135_ = 0;
v___x_136_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_134_, v___x_135_, v___x_136_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2____boxed(lean_object* v_a_139_){
_start:
{
lean_object* v_res_140_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_();
v_res_140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_140_, 0, _res.v0);
}
return v_res_140_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_147_ = lean_unsigned_to_nat(3389790427u);
v___x_148_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__27_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_149_ = l_Lean_Name_num___override(v___x_148_, v___x_147_);
return v___x_149_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_150_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__29_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_151_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_);
v___x_152_ = l_Lean_Name_str___override(v___x_151_, v___x_150_);
return v___x_152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_153_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__31_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2_));
v___x_154_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_);
v___x_155_ = l_Lean_Name_str___override(v___x_154_, v___x_153_);
return v___x_155_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = lean_unsigned_to_nat(2u);
v___x_157_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_);
v___x_158_ = l_Lean_Name_num___override(v___x_157_, v___x_156_);
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_160_; uint8_t v___x_161_; lean_object* v___x_162_; 
v___x_160_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_));
v___x_161_ = 0;
v___x_162_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_160_, v___x_161_, v___x_162_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2____boxed(lean_object* v_a_165_){
_start:
{
lean_object* v_res_166_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_();
v_res_166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_166_, 0, _res.v0);
}
return v_res_166_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_187_; uint8_t v___x_188_; lean_object* v___x_189_; 
v___x_187_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_));
v___x_188_ = 0;
v___x_189_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_187_, v___x_188_, v___x_189_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2____boxed(lean_object* v_a_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2_();
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
return v_res_193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0(lean_object* v_name_194_, lean_object* v_decl_195_, lean_object* v_ref_196_){
_start:
{
lean_object* v_defValue_198_; lean_object* v_descr_199_; lean_object* v_deprecation_x3f_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_defValue_198_ = lean_ctor_get(v_decl_195_, 0);
v_descr_199_ = lean_ctor_get(v_decl_195_, 1);
v_deprecation_x3f_200_ = lean_ctor_get(v_decl_195_, 2);
lean_inc(v_defValue_198_);
v___x_201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_201_, 0, v_defValue_198_);
lean_inc(v_deprecation_x3f_200_);
lean_inc_ref(v_descr_199_);
lean_inc_n(v_name_194_, 2);
v___x_202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_202_, 0, v_name_194_);
lean_ctor_set(v___x_202_, 1, v_ref_196_);
lean_ctor_set(v___x_202_, 2, v___x_201_);
lean_ctor_set(v___x_202_, 3, v_descr_199_);
lean_ctor_set(v___x_202_, 4, v_deprecation_x3f_200_);
v___x_203_ = lean_register_option(v_name_194_, v___x_202_);
if (lean_ptr_tag(v___x_203_) == 0)
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_dec_ref_known(v___x_203_, 1);
lean_inc(v_defValue_198_);
v___x_204_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_204_, 0, v_name_194_);
lean_ctor_set(v___x_204_, 1, v_defValue_198_);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
else
{
lean_object* v_a_206_; uint8_t v_tag_207_; 
lean_dec(v_name_194_);
v_a_206_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_203_, 1);
v_tag_207_ = 1;
struct lean_results_1 _res = {v_a_206_, v_tag_207_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_208_, lean_object* v_decl_209_, lean_object* v_ref_210_, lean_object* v_a_211_){
_start:
{
lean_object* v_res_212_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0(v_name_208_, v_decl_209_, v_ref_210_);
v_res_212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_212_, 0, _res.v0);
}
lean_dec_ref(v_decl_209_);
return v_res_212_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_));
v___x_232_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_));
v___x_233_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__5_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4__spec__0(v___x_231_, v___x_232_, v___x_233_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4____boxed(lean_object* v_a_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4_();
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
return v_res_237_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; 
v___x_238_ = lean_box(0);
v___x_239_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v___x_238_);
return v___x_240_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg(){
_start:
{
lean_object* v___x_242_; uint8_t v_tag_243_; 
v___x_242_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___closed__0);
v_tag_243_ = 1;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg___boxed(lean_object* v___y_244_){
_start:
{
lean_object* v_res_245_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg();
v_res_245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_245_, 0, _res.v0);
}
return v_res_245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0(lean_object* v_00_u03b1_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___boxed(lean_object* v_00_u03b1_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0(v_00_u03b1_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0(lean_object* v___x_268_, lean_object* v___x_269_, lean_object* v___x_270_, lean_object* v___x_271_, lean_object* v___x_272_, lean_object* v_ctor_273_, lean_object* v_args_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_){
_start:
{
lean_object* v___x_282_; uint8_t v___x_283_; 
v___x_282_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__0));
v___x_283_ = lean_string_dec_eq(v_ctor_273_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; uint8_t v___x_285_; 
v___x_284_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__1));
v___x_285_ = lean_string_dec_eq(v_ctor_273_, v___x_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__2));
v___x_287_ = lean_string_dec_eq(v_ctor_273_, v___x_286_);
if (v___x_287_ == 0)
{
lean_dec_ref(v___x_272_);
lean_dec_ref(v___x_271_);
lean_dec_ref(v___x_270_);
lean_dec_ref(v___x_269_);
lean_dec_ref(v___x_268_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg();
}
else
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___y_292_; uint8_t v___y_293_; 
v___x_290_ = l_Lean_Name_mkStr6(v___x_268_, v___x_269_, v___x_270_, v___x_271_, v___x_272_, v___x_286_);
v___x_291_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_290_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_290_, v___x_291_, v_args_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v___y_292_ = _res.v0;
v___y_293_ = _res.v1;
}
if (v___y_293_ == 0)
{
uint8_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v_tag_299_; 
lean_dec(v___y_292_);
v___x_294_ = 1;
v___x_295_ = lean_box(0);
v___x_296_ = l_Lean_Expr_const___override(v___x_290_, v___x_295_);
v___x_297_ = lean_box(v___x_294_);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v___x_296_);
v_tag_299_ = 0;
struct lean_results_1 _res = {v___x_298_, v_tag_299_};
return _res;
}
else
{
uint8_t v_tag_300_; 
lean_dec(v___x_290_);
v_tag_300_ = 1;
struct lean_results_1 _res = {v___y_292_, v_tag_300_};
return _res;
}
}
}
else
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___y_303_; uint8_t v___y_304_; 
v___x_301_ = l_Lean_Name_mkStr6(v___x_268_, v___x_269_, v___x_270_, v___x_271_, v___x_272_, v___x_284_);
v___x_302_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_301_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_301_, v___x_302_, v_args_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
uint8_t v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; uint8_t v_tag_310_; 
lean_dec(v___y_303_);
v___x_305_ = 0;
v___x_306_ = lean_box(0);
v___x_307_ = l_Lean_Expr_const___override(v___x_301_, v___x_306_);
v___x_308_ = lean_box(v___x_305_);
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v___x_307_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_309_, v_tag_310_};
return _res;
}
else
{
uint8_t v_tag_311_; 
lean_dec(v___x_301_);
v_tag_311_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_311_};
return _res;
}
}
}
else
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___y_314_; uint8_t v___y_315_; 
v___x_312_ = l_Lean_Name_mkStr6(v___x_268_, v___x_269_, v___x_270_, v___x_271_, v___x_272_, v___x_282_);
v___x_313_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_312_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_312_, v___x_313_, v_args_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
uint8_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; uint8_t v_tag_321_; 
lean_dec(v___y_314_);
v___x_316_ = 2;
v___x_317_ = lean_box(0);
v___x_318_ = l_Lean_Expr_const___override(v___x_312_, v___x_317_);
v___x_319_ = lean_box(v___x_316_);
v___x_320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_ctor_set(v___x_320_, 1, v___x_318_);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
else
{
uint8_t v_tag_322_; 
lean_dec(v___x_312_);
v_tag_322_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_322_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___boxed(lean_object* v___x_323_, lean_object* v___x_324_, lean_object* v___x_325_, lean_object* v___x_326_, lean_object* v___x_327_, lean_object* v_ctor_328_, lean_object* v_args_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0(v___x_323_, v___x_324_, v___x_325_, v___x_326_, v___x_327_, v_ctor_328_, v_args_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec_ref(v_args_329_);
lean_dec_ref(v_ctor_328_);
return v_res_337_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm(lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___f_360_; lean_object* v___x_361_; 
v___f_360_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__2));
v___x_361_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3));
return l_Lean_Elab_ConfigEval_EvalTerm_withSimpleEvalStx___redArg(v___x_361_, v___f_360_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___boxed(lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm(v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
return v_res_372_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1(void){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_374_ = lean_box(0);
v___x_375_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3));
v___x_376_ = l_Lean_Expr_const___override(v___x_375_, v___x_374_);
return v___x_376_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1);
v___x_378_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__0));
v___x_379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_379_, 0, v___x_378_);
lean_ctor_set(v___x_379_, 1, v___x_377_);
return v___x_379_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak(void){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__2);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0(lean_object* v___x_384_, lean_object* v___x_385_, lean_object* v___x_386_, lean_object* v___x_387_, lean_object* v___x_388_, lean_object* v_ctor_389_, lean_object* v_args_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_398_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__0));
v___x_399_ = lean_string_dec_eq(v_ctor_389_, v___x_398_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; uint8_t v___x_401_; 
v___x_400_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__1));
v___x_401_ = lean_string_dec_eq(v_ctor_389_, v___x_400_);
if (v___x_401_ == 0)
{
lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_402_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__2));
v___x_403_ = lean_string_dec_eq(v_ctor_389_, v___x_402_);
if (v___x_403_ == 0)
{
lean_dec_ref(v___x_388_);
lean_dec_ref(v___x_387_);
lean_dec_ref(v___x_386_);
lean_dec_ref(v___x_385_);
lean_dec_ref(v___x_384_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm_spec__0___redArg();
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___y_408_; uint8_t v___y_409_; 
v___x_406_ = l_Lean_Name_mkStr6(v___x_384_, v___x_385_, v___x_386_, v___x_387_, v___x_388_, v___x_402_);
v___x_407_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_406_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_406_, v___x_407_, v_args_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v___y_408_ = _res.v0;
v___y_409_ = _res.v1;
}
if (v___y_409_ == 0)
{
uint8_t v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v_tag_415_; 
lean_dec(v___y_408_);
v___x_410_ = 0;
v___x_411_ = lean_box(0);
v___x_412_ = l_Lean_Expr_const___override(v___x_406_, v___x_411_);
v___x_413_ = lean_box(v___x_410_);
v___x_414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
lean_ctor_set(v___x_414_, 1, v___x_412_);
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
else
{
uint8_t v_tag_416_; 
lean_dec(v___x_406_);
v_tag_416_ = 1;
struct lean_results_1 _res = {v___y_408_, v_tag_416_};
return _res;
}
}
}
else
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___y_419_; uint8_t v___y_420_; 
v___x_417_ = l_Lean_Name_mkStr6(v___x_384_, v___x_385_, v___x_386_, v___x_387_, v___x_388_, v___x_400_);
v___x_418_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_417_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_417_, v___x_418_, v_args_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
if (v___y_420_ == 0)
{
uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; uint8_t v_tag_426_; 
lean_dec(v___y_419_);
v___x_421_ = 2;
v___x_422_ = lean_box(0);
v___x_423_ = l_Lean_Expr_const___override(v___x_417_, v___x_422_);
v___x_424_ = lean_box(v___x_421_);
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_423_);
v_tag_426_ = 0;
struct lean_results_1 _res = {v___x_425_, v_tag_426_};
return _res;
}
else
{
uint8_t v_tag_427_; 
lean_dec(v___x_417_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_419_, v_tag_427_};
return _res;
}
}
}
else
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___y_430_; uint8_t v___y_431_; 
v___x_428_ = l_Lean_Name_mkStr6(v___x_384_, v___x_385_, v___x_386_, v___x_387_, v___x_388_, v___x_398_);
v___x_429_ = lean_unsigned_to_nat(0u);
lean_inc(v___x_428_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_checkExpectedNumberOfArguments(v___x_428_, v___x_429_, v_args_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
uint8_t v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v_tag_437_; 
lean_dec(v___y_430_);
v___x_432_ = 1;
v___x_433_ = lean_box(0);
v___x_434_ = l_Lean_Expr_const___override(v___x_428_, v___x_433_);
v___x_435_ = lean_box(v___x_432_);
v___x_436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v___x_434_);
v_tag_437_ = 0;
struct lean_results_1 _res = {v___x_436_, v_tag_437_};
return _res;
}
else
{
uint8_t v_tag_438_; 
lean_dec(v___x_428_);
v_tag_438_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_438_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___boxed(lean_object* v___x_439_, lean_object* v___x_440_, lean_object* v___x_441_, lean_object* v___x_442_, lean_object* v___x_443_, lean_object* v_ctor_444_, lean_object* v_args_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_){
_start:
{
lean_object* v_res_453_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0(v___x_439_, v___x_440_, v___x_441_, v___x_442_, v___x_443_, v_ctor_444_, v_args_445_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
lean_dec(v___y_451_);
lean_dec_ref(v___y_450_);
lean_dec(v___y_449_);
lean_dec_ref(v___y_448_);
lean_dec(v___y_447_);
lean_dec_ref(v___y_446_);
lean_dec_ref(v_args_445_);
lean_dec_ref(v_ctor_444_);
return v_res_453_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm(lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v___f_475_; lean_object* v___x_476_; 
v___f_475_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__1));
v___x_476_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2));
return l_Lean_Elab_ConfigEval_EvalTerm_withSimpleEvalStx___redArg(v___x_476_, v___f_475_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___boxed(lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v_res_487_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm(v_a_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
v_res_487_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_487_, 0, _res.v0);
}
lean_dec(v_a_485_);
lean_dec_ref(v_a_484_);
lean_dec(v_a_483_);
lean_dec_ref(v_a_482_);
lean_dec(v_a_481_);
lean_dec_ref(v_a_480_);
return v_res_487_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1(void){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_489_ = lean_box(0);
v___x_490_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2));
v___x_491_ = l_Lean_Expr_const___override(v___x_490_, v___x_489_);
return v___x_491_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2(void){
_start:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_492_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1);
v___x_493_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__0));
v___x_494_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v___x_492_);
return v___x_494_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode(void){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__2);
return v___x_495_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_496_ = lean_box(0);
v___x_497_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
v___x_498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v___x_496_);
return v___x_498_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg(){
_start:
{
lean_object* v___x_500_; uint8_t v_tag_501_; 
v___x_500_ = lean_obj_once(&l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0, &l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___closed__0);
v_tag_501_ = 1;
struct lean_results_1 _res = {v___x_500_, v_tag_501_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg___boxed(lean_object* v___y_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
return v_res_503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0(lean_object* v_00_u03b1_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_){
_start:
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___boxed(lean_object* v_00_u03b1_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_){
_start:
{
lean_object* v_res_518_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0(v_00_u03b1_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_);
v_res_518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_518_, 0, _res.v0);
}
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec(v___y_514_);
lean_dec_ref(v___y_513_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1(lean_object* v_msgData_519_, lean_object* v___y_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
lean_object* v___x_525_; lean_object* v_env_526_; uint8_t v___x_527_; lean_object* v_env_528_; lean_object* v___x_529_; lean_object* v_toCold_530_; lean_object* v_mctx_531_; lean_object* v_lctx_532_; lean_object* v_options_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v_tag_536_; 
v___x_525_ = lean_st_ref_get(v___y_523_);
v_env_526_ = lean_ctor_get(v___x_525_, 0);
lean_inc_ref(v_env_526_);
lean_dec(v___x_525_);
v___x_527_ = 0;
v_env_528_ = l_Lean_Environment_setRecordingDeps(v_env_526_, v___x_527_);
v___x_529_ = lean_st_ref_get(v___y_521_);
v_toCold_530_ = lean_ctor_get(v___y_522_, 0);
v_mctx_531_ = lean_ctor_get(v___x_529_, 0);
lean_inc_ref(v_mctx_531_);
lean_dec(v___x_529_);
v_lctx_532_ = lean_ctor_get(v___y_520_, 2);
v_options_533_ = lean_ctor_get(v_toCold_530_, 2);
lean_inc_ref(v_options_533_);
lean_inc_ref(v_lctx_532_);
v___x_534_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_534_, 0, v_env_528_);
lean_ctor_set(v___x_534_, 1, v_mctx_531_);
lean_ctor_set(v___x_534_, 2, v_lctx_532_);
lean_ctor_set(v___x_534_, 3, v_options_533_);
v___x_535_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_535_, 0, v___x_534_);
lean_ctor_set(v___x_535_, 1, v_msgData_519_);
v_tag_536_ = 0;
struct lean_results_1 _res = {v___x_535_, v_tag_536_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1___boxed(lean_object* v_msgData_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1(v_msgData_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(lean_object* v_msg_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
lean_object* v_ref_550_; lean_object* v___y_551_; uint8_t v___y_552_; lean_object* v___x_553_; uint8_t v_tag_554_; 
v_ref_550_ = lean_ctor_get(v___y_547_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1(v_msg_544_, v___y_545_, v___y_546_, v___y_547_, v___y_548_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
lean_inc(v_ref_550_);
v___x_553_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_553_, 0, v_ref_550_);
lean_ctor_set(v___x_553_, 1, v___y_551_);
v_tag_554_ = 1;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg___boxed(lean_object* v_msg_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v_msg_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
return v_res_561_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1(void){
_start:
{
lean_object* v___x_563_; lean_object* v___x_564_; 
v___x_563_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__0));
v___x_564_ = l_Lean_stringToMessageData(v___x_563_);
return v___x_564_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0(lean_object* v_ctor_565_, lean_object* v_args_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__0));
v___x_585_ = lean_string_dec_eq(v_ctor_565_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; uint8_t v___x_587_; 
v___x_586_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__1));
v___x_587_ = lean_string_dec_eq(v_ctor_565_, v___x_586_);
if (v___x_587_ == 0)
{
lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_588_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___lam__0___closed__2));
v___x_589_ = lean_string_dec_eq(v_ctor_565_, v___x_588_);
if (v___x_589_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_592_; lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_592_ = lean_array_get_size(v_args_566_);
v___x_593_ = lean_unsigned_to_nat(0u);
v___x_594_ = lean_nat_dec_eq(v___x_592_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___y_596_; uint8_t v___y_597_; uint8_t v_tag_598_; 
v___x_595_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_595_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
v_tag_598_ = 1;
struct lean_results_1 _res = {v___y_596_, v_tag_598_};
return _res;
}
else
{
goto v___jp_572_;
}
}
}
else
{
lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v___x_599_ = lean_array_get_size(v_args_566_);
v___x_600_ = lean_unsigned_to_nat(0u);
v___x_601_ = lean_nat_dec_eq(v___x_599_, v___x_600_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; lean_object* v___y_603_; uint8_t v___y_604_; uint8_t v_tag_605_; 
v___x_602_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_602_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
v_tag_605_ = 1;
struct lean_results_1 _res = {v___y_603_, v_tag_605_};
return _res;
}
else
{
goto v___jp_576_;
}
}
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; 
v___x_606_ = lean_array_get_size(v_args_566_);
v___x_607_ = lean_unsigned_to_nat(0u);
v___x_608_ = lean_nat_dec_eq(v___x_606_, v___x_607_);
if (v___x_608_ == 0)
{
lean_object* v___x_609_; lean_object* v___y_610_; uint8_t v___y_611_; uint8_t v_tag_612_; 
v___x_609_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_609_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
v_tag_612_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_612_};
return _res;
}
else
{
goto v___jp_580_;
}
}
v___jp_572_:
{
uint8_t v___x_573_; uint8_t v_tag_574_; lean_object* v___x_575_; 
v___x_573_ = 1;
v_tag_574_ = 0;
v___x_575_ = lean_box(v___x_573_);
struct lean_results_1 _res = {v___x_575_, v_tag_574_};
return _res;
}
v___jp_576_:
{
uint8_t v___x_577_; uint8_t v_tag_578_; lean_object* v___x_579_; 
v___x_577_ = 0;
v_tag_578_ = 0;
v___x_579_ = lean_box(v___x_577_);
struct lean_results_1 _res = {v___x_579_, v_tag_578_};
return _res;
}
v___jp_580_:
{
uint8_t v___x_581_; uint8_t v_tag_582_; lean_object* v___x_583_; 
v___x_581_ = 2;
v_tag_582_ = 0;
v___x_583_ = lean_box(v___x_581_);
struct lean_results_1 _res = {v___x_583_, v_tag_582_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___boxed(lean_object* v_ctor_613_, lean_object* v_args_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
lean_object* v_res_620_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0(v_ctor_613_, v_args_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec_ref(v_args_614_);
lean_dec_ref(v_ctor_613_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr(lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v___f_628_; lean_object* v___x_629_; 
v___f_628_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___closed__0));
v___x_629_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm___closed__3));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_629_, v___f_628_, v_a_622_, v_a_623_, v_a_624_, v_a_625_, v_a_626_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___boxed(lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr(v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
return v_res_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1(lean_object* v_00_u03b1_639_, lean_object* v_msg_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v_msg_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___boxed(lean_object* v_00_u03b1_648_, lean_object* v_msg_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_res_655_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1(v_00_u03b1_648_, v_msg_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
return v_res_655_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1(void){
_start:
{
lean_object* v___x_657_; lean_object* v___x_658_; 
v___x_657_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1);
v___x_658_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_658_, 0, v___x_657_);
return v___x_658_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2(void){
_start:
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_659_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1);
v___x_660_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__0));
v___x_661_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_661_, 0, v___x_660_);
lean_ctor_set(v___x_661_, 1, v___x_659_);
return v___x_661_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak(void){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__2);
return v___x_662_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0(lean_object* v_ctor_663_, lean_object* v_args_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v___x_682_; uint8_t v___x_683_; 
v___x_682_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__0));
v___x_683_ = lean_string_dec_eq(v_ctor_663_, v___x_682_);
if (v___x_683_ == 0)
{
lean_object* v___x_684_; uint8_t v___x_685_; 
v___x_684_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__1));
v___x_685_ = lean_string_dec_eq(v_ctor_663_, v___x_684_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; uint8_t v___x_687_; 
v___x_686_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___lam__0___closed__2));
v___x_687_ = lean_string_dec_eq(v_ctor_663_, v___x_686_);
if (v___x_687_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v___x_690_ = lean_array_get_size(v_args_664_);
v___x_691_ = lean_unsigned_to_nat(0u);
v___x_692_ = lean_nat_dec_eq(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; lean_object* v___y_694_; uint8_t v___y_695_; uint8_t v_tag_696_; 
v___x_693_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_693_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_694_ = _res.v0;
v___y_695_ = _res.v1;
}
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_694_, v_tag_696_};
return _res;
}
else
{
goto v___jp_670_;
}
}
}
else
{
lean_object* v___x_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v___x_697_ = lean_array_get_size(v_args_664_);
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = lean_nat_dec_eq(v___x_697_, v___x_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; lean_object* v___y_701_; uint8_t v___y_702_; uint8_t v_tag_703_; 
v___x_700_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_700_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
v_tag_703_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_703_};
return _res;
}
else
{
goto v___jp_674_;
}
}
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v___x_704_ = lean_array_get_size(v_args_664_);
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = lean_nat_dec_eq(v___x_704_, v___x_705_);
if (v___x_706_ == 0)
{
lean_object* v___x_707_; lean_object* v___y_708_; uint8_t v___y_709_; uint8_t v_tag_710_; 
v___x_707_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_707_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v___y_708_ = _res.v0;
v___y_709_ = _res.v1;
}
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_708_, v_tag_710_};
return _res;
}
else
{
goto v___jp_678_;
}
}
v___jp_670_:
{
uint8_t v___x_671_; uint8_t v_tag_672_; lean_object* v___x_673_; 
v___x_671_ = 0;
v_tag_672_ = 0;
v___x_673_ = lean_box(v___x_671_);
struct lean_results_1 _res = {v___x_673_, v_tag_672_};
return _res;
}
v___jp_674_:
{
uint8_t v___x_675_; uint8_t v_tag_676_; lean_object* v___x_677_; 
v___x_675_ = 2;
v_tag_676_ = 0;
v___x_677_ = lean_box(v___x_675_);
struct lean_results_1 _res = {v___x_677_, v_tag_676_};
return _res;
}
v___jp_678_:
{
uint8_t v___x_679_; uint8_t v_tag_680_; lean_object* v___x_681_; 
v___x_679_ = 1;
v_tag_680_ = 0;
v___x_681_ = lean_box(v___x_679_);
struct lean_results_1 _res = {v___x_681_, v_tag_680_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0___boxed(lean_object* v_ctor_711_, lean_object* v_args_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___lam__0(v_ctor_711_, v_args_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec_ref(v_args_712_);
lean_dec_ref(v_ctor_711_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr(lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v___f_726_; lean_object* v___x_727_; 
v___f_726_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___closed__0));
v___x_727_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm___closed__2));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_727_, v___f_726_, v_a_720_, v_a_721_, v_a_722_, v_a_723_, v_a_724_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr___boxed(lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr(v_a_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
return v_res_736_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1(void){
_start:
{
lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_738_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1);
v___x_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_739_, 0, v___x_738_);
return v___x_739_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2(void){
_start:
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_740_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1);
v___x_741_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__0));
v___x_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
lean_ctor_set(v___x_742_, 1, v___x_740_);
return v___x_742_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode(void){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__2);
return v___x_743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0(lean_object* v___x_745_, lean_object* v_ctor_746_, lean_object* v_args_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_){
_start:
{
lean_object* v___x_867_; uint8_t v___x_868_; 
v___x_867_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___closed__0));
v___x_868_ = lean_string_dec_eq(v_ctor_746_, v___x_867_);
if (v___x_868_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_871_ = lean_array_get_size(v_args_747_);
v___x_872_ = lean_unsigned_to_nat(19u);
v___x_873_ = lean_nat_dec_eq(v___x_871_, v___x_872_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; lean_object* v___y_875_; uint8_t v___y_876_; uint8_t v_tag_877_; 
v___x_874_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_874_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_875_ = _res.v0;
v___y_876_ = _res.v1;
}
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_875_, v_tag_877_};
return _res;
}
else
{
goto v___jp_753_;
}
}
v___jp_753_:
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___y_756_; uint8_t v___y_757_; 
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_754_);
lean_inc(v___x_755_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v___x_755_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
if (v___y_757_ == 0)
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___y_760_; uint8_t v___y_761_; 
v___x_758_ = lean_unsigned_to_nat(1u);
v___x_759_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_758_);
lean_inc(v___x_759_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_759_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
if (v___y_761_ == 0)
{
lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___y_764_; uint8_t v___y_765_; 
v___x_762_ = lean_unsigned_to_nat(2u);
v___x_763_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_762_);
lean_inc(v___x_763_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_763_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___y_768_; uint8_t v___y_769_; 
v___x_766_ = lean_unsigned_to_nat(3u);
v___x_767_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_766_);
lean_inc(v___x_767_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_767_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_768_ = _res.v0;
v___y_769_ = _res.v1;
}
if (v___y_769_ == 0)
{
lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v___y_772_; uint8_t v___y_773_; 
v___x_770_ = lean_unsigned_to_nat(4u);
v___x_771_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_770_);
lean_inc(v___x_771_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_771_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
if (v___y_773_ == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
v___x_774_ = lean_unsigned_to_nat(5u);
v___x_775_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_774_);
lean_inc(v___x_775_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_775_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
if (v___y_777_ == 0)
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
v___x_778_ = lean_unsigned_to_nat(6u);
v___x_779_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_778_);
lean_inc(v___x_779_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_779_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___y_784_; uint8_t v___y_785_; 
v___x_782_ = lean_unsigned_to_nat(7u);
v___x_783_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_782_);
lean_inc(v___x_783_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_783_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
if (v___y_785_ == 0)
{
lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___y_788_; uint8_t v___y_789_; 
v___x_786_ = lean_unsigned_to_nat(8u);
v___x_787_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_786_);
lean_inc(v___x_787_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_787_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_788_ = _res.v0;
v___y_789_ = _res.v1;
}
if (v___y_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___y_792_; uint8_t v___y_793_; 
v___x_790_ = lean_unsigned_to_nat(9u);
v___x_791_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_790_);
lean_inc(v___x_791_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_791_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_792_ = _res.v0;
v___y_793_ = _res.v1;
}
if (v___y_793_ == 0)
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___y_796_; uint8_t v___y_797_; 
v___x_794_ = lean_unsigned_to_nat(10u);
v___x_795_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_794_);
lean_inc(v___x_795_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v___x_795_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_796_ = _res.v0;
v___y_797_ = _res.v1;
}
if (v___y_797_ == 0)
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___y_800_; uint8_t v___y_801_; 
v___x_798_ = lean_unsigned_to_nat(11u);
v___x_799_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_798_);
lean_inc(v___x_799_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_799_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___y_804_; uint8_t v___y_805_; 
v___x_802_ = lean_unsigned_to_nat(12u);
v___x_803_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_802_);
lean_inc(v___x_803_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr(v___x_803_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_804_ = _res.v0;
v___y_805_ = _res.v1;
}
if (v___y_805_ == 0)
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
v___x_806_ = lean_unsigned_to_nat(13u);
v___x_807_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_806_);
lean_inc(v___x_807_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_807_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___y_812_; uint8_t v___y_813_; 
v___x_810_ = lean_unsigned_to_nat(14u);
v___x_811_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_810_);
lean_inc(v___x_811_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v___x_811_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_812_ = _res.v0;
v___y_813_ = _res.v1;
}
if (v___y_813_ == 0)
{
lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___y_816_; uint8_t v___y_817_; 
v___x_814_ = lean_unsigned_to_nat(15u);
v___x_815_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_814_);
lean_inc(v___x_815_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_815_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_816_ = _res.v0;
v___y_817_ = _res.v1;
}
if (v___y_817_ == 0)
{
lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___y_820_; uint8_t v___y_821_; 
v___x_818_ = lean_unsigned_to_nat(16u);
v___x_819_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_818_);
lean_inc(v___x_819_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr(v___x_819_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_820_ = _res.v0;
v___y_821_ = _res.v1;
}
if (v___y_821_ == 0)
{
lean_object* v___x_822_; lean_object* v___x_823_; lean_object* v___y_824_; uint8_t v___y_825_; 
v___x_822_ = lean_unsigned_to_nat(17u);
v___x_823_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_822_);
lean_inc(v___x_823_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_823_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_824_ = _res.v0;
v___y_825_ = _res.v1;
}
if (v___y_825_ == 0)
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___y_828_; uint8_t v___y_829_; 
v___x_826_ = lean_unsigned_to_nat(18u);
v___x_827_ = lean_array_get_borrowed(v___x_745_, v_args_747_, v___x_826_);
lean_inc(v___x_827_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v___x_827_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
if (v___y_829_ == 0)
{
lean_object* v___x_830_; uint8_t v___x_831_; uint8_t v___x_832_; uint8_t v___x_833_; uint8_t v___x_834_; uint8_t v___x_835_; uint8_t v___x_836_; uint8_t v___x_837_; uint8_t v___x_838_; uint8_t v___x_839_; uint8_t v___x_840_; uint8_t v___x_841_; uint8_t v___x_842_; uint8_t v___x_843_; uint8_t v___x_844_; uint8_t v___x_845_; uint8_t v___x_846_; uint8_t v_tag_847_; 
v___x_830_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v___x_830_, 0, v___y_756_);
lean_ctor_set(v___x_830_, 1, v___y_796_);
lean_ctor_set(v___x_830_, 2, v___y_812_);
v___x_831_ = lean_unbox(v___y_760_);
lean_dec(v___y_760_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3, v___x_831_);
v___x_832_ = lean_unbox(v___y_764_);
lean_dec(v___y_764_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 1, v___x_832_);
v___x_833_ = lean_unbox(v___y_768_);
lean_dec(v___y_768_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 2, v___x_833_);
v___x_834_ = lean_unbox(v___y_772_);
lean_dec(v___y_772_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 3, v___x_834_);
v___x_835_ = lean_unbox(v___y_776_);
lean_dec(v___y_776_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 4, v___x_835_);
v___x_836_ = lean_unbox(v___y_780_);
lean_dec(v___y_780_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 5, v___x_836_);
v___x_837_ = lean_unbox(v___y_784_);
lean_dec(v___y_784_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 6, v___x_837_);
v___x_838_ = lean_unbox(v___y_788_);
lean_dec(v___y_788_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 7, v___x_838_);
v___x_839_ = lean_unbox(v___y_792_);
lean_dec(v___y_792_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 8, v___x_839_);
v___x_840_ = lean_unbox(v___y_800_);
lean_dec(v___y_800_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 9, v___x_840_);
v___x_841_ = lean_unbox(v___y_804_);
lean_dec(v___y_804_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 10, v___x_841_);
v___x_842_ = lean_unbox(v___y_808_);
lean_dec(v___y_808_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 11, v___x_842_);
v___x_843_ = lean_unbox(v___y_816_);
lean_dec(v___y_816_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 12, v___x_843_);
v___x_844_ = lean_unbox(v___y_820_);
lean_dec(v___y_820_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 13, v___x_844_);
v___x_845_ = lean_unbox(v___y_824_);
lean_dec(v___y_824_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 14, v___x_845_);
v___x_846_ = lean_unbox(v___y_828_);
lean_dec(v___y_828_);
lean_ctor_set_uint8(v___x_830_, sizeof(void*)*3 + 15, v___x_846_);
v_tag_847_ = 0;
struct lean_results_1 _res = {v___x_830_, v_tag_847_};
return _res;
}
else
{
uint8_t v_tag_848_; 
lean_dec(v___y_824_);
lean_dec(v___y_820_);
lean_dec(v___y_816_);
lean_dec(v___y_812_);
lean_dec(v___y_808_);
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_848_ = 1;
struct lean_results_1 _res = {v___y_828_, v_tag_848_};
return _res;
}
}
else
{
uint8_t v_tag_849_; 
lean_dec(v___y_820_);
lean_dec(v___y_816_);
lean_dec(v___y_812_);
lean_dec(v___y_808_);
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_849_ = 1;
struct lean_results_1 _res = {v___y_824_, v_tag_849_};
return _res;
}
}
else
{
uint8_t v_tag_850_; 
lean_dec(v___y_816_);
lean_dec(v___y_812_);
lean_dec(v___y_808_);
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_850_ = 1;
struct lean_results_1 _res = {v___y_820_, v_tag_850_};
return _res;
}
}
else
{
uint8_t v_tag_851_; 
lean_dec(v___y_812_);
lean_dec(v___y_808_);
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_851_ = 1;
struct lean_results_1 _res = {v___y_816_, v_tag_851_};
return _res;
}
}
else
{
uint8_t v_tag_852_; 
lean_dec(v___y_808_);
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_852_ = 1;
struct lean_results_1 _res = {v___y_812_, v_tag_852_};
return _res;
}
}
else
{
uint8_t v_tag_853_; 
lean_dec(v___y_804_);
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_853_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_853_};
return _res;
}
}
else
{
uint8_t v_tag_854_; 
lean_dec(v___y_800_);
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_854_ = 1;
struct lean_results_1 _res = {v___y_804_, v_tag_854_};
return _res;
}
}
else
{
uint8_t v_tag_855_; 
lean_dec(v___y_796_);
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_855_ = 1;
struct lean_results_1 _res = {v___y_800_, v_tag_855_};
return _res;
}
}
else
{
uint8_t v_tag_856_; 
lean_dec(v___y_792_);
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_856_ = 1;
struct lean_results_1 _res = {v___y_796_, v_tag_856_};
return _res;
}
}
else
{
uint8_t v_tag_857_; 
lean_dec(v___y_788_);
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_857_ = 1;
struct lean_results_1 _res = {v___y_792_, v_tag_857_};
return _res;
}
}
else
{
uint8_t v_tag_858_; 
lean_dec(v___y_784_);
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_858_ = 1;
struct lean_results_1 _res = {v___y_788_, v_tag_858_};
return _res;
}
}
else
{
uint8_t v_tag_859_; 
lean_dec(v___y_780_);
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_784_, v_tag_859_};
return _res;
}
}
else
{
uint8_t v_tag_860_; 
lean_dec(v___y_776_);
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_860_ = 1;
struct lean_results_1 _res = {v___y_780_, v_tag_860_};
return _res;
}
}
else
{
uint8_t v_tag_861_; 
lean_dec(v___y_772_);
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_776_, v_tag_861_};
return _res;
}
}
else
{
uint8_t v_tag_862_; 
lean_dec(v___y_768_);
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_862_ = 1;
struct lean_results_1 _res = {v___y_772_, v_tag_862_};
return _res;
}
}
else
{
uint8_t v_tag_863_; 
lean_dec(v___y_764_);
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_768_, v_tag_863_};
return _res;
}
}
else
{
uint8_t v_tag_864_; 
lean_dec(v___y_760_);
lean_dec(v___y_756_);
v_tag_864_ = 1;
struct lean_results_1 _res = {v___y_764_, v_tag_864_};
return _res;
}
}
else
{
uint8_t v_tag_865_; 
lean_dec(v___y_756_);
v_tag_865_ = 1;
struct lean_results_1 _res = {v___y_760_, v_tag_865_};
return _res;
}
}
else
{
uint8_t v_tag_866_; 
v_tag_866_ = 1;
struct lean_results_1 _res = {v___y_756_, v_tag_866_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___boxed(lean_object* v___x_878_, lean_object* v_ctor_879_, lean_object* v_args_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_){
_start:
{
lean_object* v_res_886_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0(v___x_878_, v_ctor_879_, v_args_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_);
v_res_886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_886_, 0, _res.v0);
}
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec_ref(v_args_880_);
lean_dec_ref(v_ctor_879_);
lean_dec_ref(v___x_878_);
return v_res_886_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_887_; lean_object* v___f_888_; 
v___x_887_ = l_Lean_instInhabitedExpr;
v___f_888_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_888_, 0, v___x_887_);
return v___f_888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr(lean_object* v_a_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_){
_start:
{
lean_object* v___f_902_; lean_object* v___x_903_; 
v___f_902_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__0);
v___x_903_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_903_, v___f_902_, v_a_896_, v_a_897_, v_a_898_, v_a_899_, v_a_900_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___boxed(lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr(v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
return v_res_912_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1(void){
_start:
{
lean_object* v___x_914_; lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_914_ = lean_box(0);
v___x_915_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2));
v___x_916_ = l_Lean_Expr_const___override(v___x_915_, v___x_914_);
return v___x_916_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2(void){
_start:
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1);
v___x_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_918_, 0, v___x_917_);
return v___x_918_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3(void){
_start:
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_919_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2);
v___x_920_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__0));
v___x_921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
lean_ctor_set(v___x_921_, 1, v___x_919_);
return v___x_921_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig(void){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__3);
return v___x_922_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_923_ = lean_box(0);
v___x_924_ = l_Lean_Elab_abortTermExceptionId;
v___x_925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v___x_923_);
return v___x_925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg(){
_start:
{
lean_object* v___x_927_; uint8_t v_tag_928_; 
v___x_927_ = lean_obj_once(&l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0, &l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___closed__0);
v_tag_928_ = 1;
struct lean_results_1 _res = {v___x_927_, v_tag_928_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg___boxed(lean_object* v___y_929_){
_start:
{
lean_object* v_res_930_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
return v_res_930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(lean_object* v_e_931_, lean_object* v___y_932_){
_start:
{
uint8_t v___x_934_; 
v___x_934_ = l_Lean_Expr_hasMVar(v_e_931_);
if (v___x_934_ == 0)
{
uint8_t v_tag_935_; 
v_tag_935_ = 0;
struct lean_results_1 _res = {v_e_931_, v_tag_935_};
return _res;
}
else
{
lean_object* v___x_936_; lean_object* v_mctx_937_; lean_object* v___x_938_; lean_object* v_fst_939_; lean_object* v_snd_940_; lean_object* v___x_941_; lean_object* v_cache_942_; lean_object* v_zetaDeltaFVarIds_943_; lean_object* v_postponed_944_; lean_object* v_diag_945_; lean_object* v___x_947_; uint8_t v_isShared_948_; uint8_t v_isSharedCheck_954_; 
v___x_936_ = lean_st_ref_get(v___y_932_);
v_mctx_937_ = lean_ctor_get(v___x_936_, 0);
lean_inc_ref(v_mctx_937_);
lean_dec(v___x_936_);
v___x_938_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_931_, v_mctx_937_);
v_fst_939_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_fst_939_);
v_snd_940_ = lean_ctor_get(v___x_938_, 1);
lean_inc(v_snd_940_);
lean_dec_ref(v___x_938_);
v___x_941_ = lean_st_ref_take(v___y_932_);
v_cache_942_ = lean_ctor_get(v___x_941_, 1);
v_zetaDeltaFVarIds_943_ = lean_ctor_get(v___x_941_, 2);
v_postponed_944_ = lean_ctor_get(v___x_941_, 3);
v_diag_945_ = lean_ctor_get(v___x_941_, 4);
v_isSharedCheck_954_ = !lean_is_exclusive(v___x_941_);
if (v_isSharedCheck_954_ == 0)
{
lean_object* v_unused_955_; 
v_unused_955_ = lean_ctor_get(v___x_941_, 0);
lean_dec(v_unused_955_);
v___x_947_ = v___x_941_;
v_isShared_948_ = v_isSharedCheck_954_;
goto v_resetjp_946_;
}
else
{
lean_inc(v_diag_945_);
lean_inc(v_postponed_944_);
lean_inc(v_zetaDeltaFVarIds_943_);
lean_inc(v_cache_942_);
lean_dec(v___x_941_);
v___x_947_ = lean_box(0);
v_isShared_948_ = v_isSharedCheck_954_;
goto v_resetjp_946_;
}
v_resetjp_946_:
{
lean_object* v___x_950_; 
if (v_isShared_948_ == 0)
{
lean_ctor_set(v___x_947_, 0, v_snd_940_);
v___x_950_ = v___x_947_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_953_; 
v_reuseFailAlloc_953_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_953_, 0, v_snd_940_);
lean_ctor_set(v_reuseFailAlloc_953_, 1, v_cache_942_);
lean_ctor_set(v_reuseFailAlloc_953_, 2, v_zetaDeltaFVarIds_943_);
lean_ctor_set(v_reuseFailAlloc_953_, 3, v_postponed_944_);
lean_ctor_set(v_reuseFailAlloc_953_, 4, v_diag_945_);
v___x_950_ = v_reuseFailAlloc_953_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_951_; uint8_t v_tag_952_; 
v___x_951_ = lean_st_ref_put(v___y_932_, v___x_950_);
v_tag_952_ = 0;
struct lean_results_1 _res = {v_fst_939_, v_tag_952_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg___boxed(lean_object* v_e_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v_res_959_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v_e_956_, v___y_957_);
v_res_959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_959_, 0, _res.v0);
}
lean_dec(v___y_957_);
return v_res_959_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(lean_object* v_opts_960_, lean_object* v_opt_961_){
_start:
{
lean_object* v_name_962_; lean_object* v_defValue_963_; lean_object* v_map_964_; lean_object* v___x_965_; 
v_name_962_ = lean_ctor_get(v_opt_961_, 0);
v_defValue_963_ = lean_ctor_get(v_opt_961_, 1);
v_map_964_ = lean_ctor_get(v_opts_960_, 0);
v___x_965_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_964_, v_name_962_);
if (!lean_is_scalar(v___x_965_))
{
lean_object* v_val_967_; 
v_val_967_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_val_967_);
lean_dec_ref_known(v___x_965_, 1);
if (lean_obj_tag(v_val_967_) == 1)
{
uint8_t v_v_968_; 
v_v_968_ = lean_ctor_get_uint8(v_val_967_, 0);
lean_dec_ref_known(v_val_967_, 0);
return v_v_968_;
}
else
{
uint8_t v___x_969_; 
lean_dec(v_val_967_);
v___x_969_ = lean_unbox(v_defValue_963_);
return v___x_969_;
}
}
else
{
uint8_t v___x_966_; 
v___x_966_ = lean_unbox(v_defValue_963_);
return v___x_966_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10___boxed(lean_object* v_opts_970_, lean_object* v_opt_971_){
_start:
{
uint8_t v_res_972_; lean_object* v_r_973_; 
v_res_972_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(v_opts_970_, v_opt_971_);
lean_dec_ref(v_opt_971_);
lean_dec_ref(v_opts_970_);
v_r_973_ = lean_box(v_res_972_);
return v_r_973_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(lean_object* v_x_981_, lean_object* v_x_982_){
_start:
{
if (!lean_is_scalar(v_x_982_))
{
lean_object* v_head_983_; lean_object* v_tail_984_; lean_object* v___x_986_; uint8_t v_isShared_987_; uint8_t v_isSharedCheck_1006_; 
v_head_983_ = lean_ctor_get(v_x_982_, 0);
v_tail_984_ = lean_ctor_get(v_x_982_, 1);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_x_982_);
if (v_isSharedCheck_1006_ == 0)
{
v___x_986_ = v_x_982_;
v_isShared_987_ = v_isSharedCheck_1006_;
goto v_resetjp_985_;
}
else
{
lean_inc(v_tail_984_);
lean_inc(v_head_983_);
lean_dec(v_x_982_);
v___x_986_ = lean_box(0);
v_isShared_987_ = v_isSharedCheck_1006_;
goto v_resetjp_985_;
}
v_resetjp_985_:
{
lean_object* v_before_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_1004_; 
v_before_988_ = lean_ctor_get(v_head_983_, 0);
v_isSharedCheck_1004_ = !lean_is_exclusive(v_head_983_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v_head_983_, 1);
lean_dec(v_unused_1005_);
v___x_990_ = v_head_983_;
v_isShared_991_ = v_isSharedCheck_1004_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_before_988_);
lean_dec(v_head_983_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_1004_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_994_; 
v___x_992_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0));
if (v_isShared_991_ == 0)
{
lean_ctor_set_tag(v___x_990_, 8);
lean_ctor_set(v___x_990_, 1, v___x_992_);
lean_ctor_set(v___x_990_, 0, v_x_981_);
v___x_994_ = v___x_990_;
goto v_reusejp_993_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_x_981_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v___x_992_);
v___x_994_ = v_reuseFailAlloc_1003_;
goto v_reusejp_993_;
}
v_reusejp_993_:
{
lean_object* v___x_995_; lean_object* v___x_997_; 
v___x_995_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__3));
if (v_isShared_987_ == 0)
{
lean_ctor_set_tag(v___x_986_, 8);
lean_ctor_set(v___x_986_, 1, v___x_995_);
lean_ctor_set(v___x_986_, 0, v___x_994_);
v___x_997_ = v___x_986_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_994_);
lean_ctor_set(v_reuseFailAlloc_1002_, 1, v___x_995_);
v___x_997_ = v_reuseFailAlloc_1002_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_998_ = l_Lean_MessageData_ofSyntax(v_before_988_);
v___x_999_ = l_Lean_indentD(v___x_998_);
v___x_1000_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1000_, 0, v___x_997_);
lean_ctor_set(v___x_1000_, 1, v___x_999_);
v_x_981_ = v___x_1000_;
v_x_982_ = v_tail_984_;
goto _start;
}
}
}
}
}
else
{
return v_x_981_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(lean_object* v_msgData_1012_, lean_object* v_macroStack_1013_, lean_object* v___y_1014_){
_start:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1016_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1014_);
v___x_1017_ = l_Lean_Elab_pp_macroStack;
v___x_1018_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__10(v___x_1016_, v___x_1017_);
lean_dec_ref(v___x_1016_);
if (v___x_1018_ == 0)
{
uint8_t v_tag_1019_; 
lean_dec(v_macroStack_1013_);
v_tag_1019_ = 0;
struct lean_results_1 _res = {v_msgData_1012_, v_tag_1019_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1013_))
{
lean_object* v_head_1021_; lean_object* v_after_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1037_; 
v_head_1021_ = lean_ctor_get(v_macroStack_1013_, 0);
lean_inc(v_head_1021_);
v_after_1022_ = lean_ctor_get(v_head_1021_, 1);
v_isSharedCheck_1037_ = !lean_is_exclusive(v_head_1021_);
if (v_isSharedCheck_1037_ == 0)
{
lean_object* v_unused_1038_; 
v_unused_1038_ = lean_ctor_get(v_head_1021_, 0);
lean_dec(v_unused_1038_);
v___x_1024_ = v_head_1021_;
v_isShared_1025_ = v_isSharedCheck_1037_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_after_1022_);
lean_dec(v_head_1021_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1037_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1026_; lean_object* v___x_1028_; 
v___x_1026_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11___closed__0));
if (v_isShared_1025_ == 0)
{
lean_ctor_set_tag(v___x_1024_, 8);
lean_ctor_set(v___x_1024_, 1, v___x_1026_);
lean_ctor_set(v___x_1024_, 0, v_msgData_1012_);
v___x_1028_ = v___x_1024_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_msgData_1012_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v___x_1026_);
v___x_1028_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v_msgData_1033_; lean_object* v___x_1034_; uint8_t v_tag_1035_; 
v___x_1029_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___closed__2));
v___x_1030_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1028_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
v___x_1031_ = l_Lean_MessageData_ofSyntax(v_after_1022_);
v___x_1032_ = l_Lean_indentD(v___x_1031_);
v_msgData_1033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1033_, 0, v___x_1030_);
lean_ctor_set(v_msgData_1033_, 1, v___x_1032_);
v___x_1034_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8_spec__11(v_msgData_1033_, v_macroStack_1013_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
}
}
else
{
uint8_t v_tag_1020_; 
v_tag_1020_ = 0;
struct lean_results_1 _res = {v_msgData_1012_, v_tag_1020_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg___boxed(lean_object* v_msgData_1039_, lean_object* v_macroStack_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_res_1043_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v_msgData_1039_, v_macroStack_1040_, v___y_1041_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec_ref(v___y_1041_);
return v_res_1043_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(lean_object* v_msg_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_){
_start:
{
lean_object* v_ref_1052_; lean_object* v_macroStack_1053_; lean_object* v___x_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; lean_object* v___y_1057_; uint8_t v___y_1058_; lean_object* v___x_1059_; uint8_t v_tag_1060_; 
v_ref_1052_ = lean_ctor_get(v___y_1049_, 2);
v_macroStack_1053_ = lean_ctor_get(v___y_1045_, 1);
v___x_1054_ = l_Lean_Elab_getBetterRef(v_ref_1052_, v_macroStack_1053_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1_spec__1(v_msg_1044_, v___y_1047_, v___y_1048_, v___y_1049_, v___y_1050_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
lean_inc(v_macroStack_1053_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v___y_1055_, v_macroStack_1053_, v___y_1049_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v___x_1054_);
lean_ctor_set(v___x_1059_, 1, v___y_1057_);
v_tag_1060_ = 1;
struct lean_results_1 _res = {v___x_1059_, v_tag_1060_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg___boxed(lean_object* v_msg_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v_res_1069_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v_msg_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_);
v_res_1069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1069_, 0, _res.v0);
}
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
return v_res_1069_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__0));
v___x_1072_ = l_Lean_stringToMessageData(v___x_1071_);
return v___x_1072_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1073_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode___closed__1);
v___x_1074_ = l_Lean_MessageData_ofExpr(v___x_1073_);
return v___x_1074_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; 
v___x_1075_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__2);
v___x_1076_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1);
v___x_1077_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v___x_1075_);
return v___x_1077_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5(void){
_start:
{
lean_object* v___x_1079_; lean_object* v___x_1080_; 
v___x_1079_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__4));
v___x_1080_ = l_Lean_stringToMessageData(v___x_1079_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_1082_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__3);
v___x_1083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1083_, 0, v___x_1082_);
lean_ctor_set(v___x_1083_, 1, v___x_1081_);
return v___x_1083_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; 
v___x_1085_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__7));
v___x_1086_ = l_Lean_stringToMessageData(v___x_1085_);
return v___x_1086_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__9));
v___x_1089_ = l_Lean_stringToMessageData(v___x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2(lean_object* v_stx_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_){
_start:
{
lean_object* v_ty_x3f_1098_; uint8_t v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v_toCold_1104_; lean_object* v_currRecDepth_1105_; lean_object* v_ref_1106_; uint16_t v_optionFlags_1107_; uint8_t v_suppressElabErrors_1108_; uint8_t v_checkDeprecated_1109_; uint8_t v_isRecordingDeps_1110_; uint8_t v___x_1111_; lean_object* v_ref_1112_; lean_object* v___x_1113_; lean_object* v___y_1114_; uint8_t v___y_1115_; 
v_ty_x3f_1098_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode___closed__1);
v___x_1099_ = 1;
v___x_1100_ = lean_box(0);
v___x_1101_ = lean_box(v___x_1099_);
v___x_1102_ = lean_box(v___x_1099_);
lean_inc(v_stx_1090_);
v___x_1103_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_1103_, 0, v_stx_1090_);
lean_closure_set(v___x_1103_, 1, v_ty_x3f_1098_);
lean_closure_set(v___x_1103_, 2, v___x_1101_);
lean_closure_set(v___x_1103_, 3, v___x_1102_);
lean_closure_set(v___x_1103_, 4, v___x_1100_);
v_toCold_1104_ = lean_ctor_get(v_a_1095_, 0);
v_currRecDepth_1105_ = lean_ctor_get(v_a_1095_, 1);
v_ref_1106_ = lean_ctor_get(v_a_1095_, 2);
v_optionFlags_1107_ = lean_ctor_get_uint16(v_a_1095_, sizeof(void*)*3);
v_suppressElabErrors_1108_ = lean_ctor_get_uint8(v_a_1095_, sizeof(void*)*3 + 2);
v_checkDeprecated_1109_ = lean_ctor_get_uint8(v_a_1095_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1110_ = lean_ctor_get_uint8(v_a_1095_, sizeof(void*)*3 + 4);
v___x_1111_ = 1;
v_ref_1112_ = l_Lean_replaceRef(v_stx_1090_, v_ref_1106_);
lean_dec(v_stx_1090_);
lean_inc(v_currRecDepth_1105_);
lean_inc_ref(v_toCold_1104_);
v___x_1113_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1113_, 0, v_toCold_1104_);
lean_ctor_set(v___x_1113_, 1, v_currRecDepth_1105_);
lean_ctor_set(v___x_1113_, 2, v_ref_1112_);
lean_ctor_set_uint16(v___x_1113_, sizeof(void*)*3, v_optionFlags_1107_);
lean_ctor_set_uint8(v___x_1113_, sizeof(void*)*3 + 2, v_suppressElabErrors_1108_);
lean_ctor_set_uint8(v___x_1113_, sizeof(void*)*3 + 3, v_checkDeprecated_1109_);
lean_ctor_set_uint8(v___x_1113_, sizeof(void*)*3 + 4, v_isRecordingDeps_1110_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1103_, v___x_1111_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_, v___x_1113_, v_a_1096_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
if (v___y_1115_ == 0)
{
lean_object* v___y_1116_; uint8_t v___y_1117_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___y_1148_; lean_object* v___y_1149_; lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1169_; lean_object* v___y_1170_; uint8_t v___x_1177_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_1114_, v_a_1094_);
v___y_1116_ = _res.v0;
v___y_1117_ = _res.v1;
}
v___x_1177_ = l_Lean_Expr_hasSorry(v___y_1116_);
if (v___x_1177_ == 0)
{
v___y_1148_ = v_a_1091_;
v___y_1149_ = v_a_1092_;
v___y_1150_ = v_a_1093_;
v___y_1151_ = v_a_1094_;
v___y_1152_ = v___x_1113_;
v___y_1153_ = v_a_1096_;
goto v___jp_1147_;
}
else
{
uint8_t v___x_1178_; 
v___x_1178_ = l_Lean_Expr_hasSyntheticSorry(v___y_1116_);
if (v___x_1178_ == 0)
{
v___y_1165_ = v_a_1091_;
v___y_1166_ = v_a_1092_;
v___y_1167_ = v_a_1093_;
v___y_1168_ = v_a_1094_;
v___y_1169_ = v___x_1113_;
v___y_1170_ = v_a_1096_;
goto v___jp_1164_;
}
else
{
lean_object* v___y_1179_; uint8_t v___y_1180_; uint8_t v_tag_1181_; 
lean_dec(v___y_1116_);
lean_dec_ref_known(v___x_1113_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1179_ = _res.v0;
v___y_1180_ = _res.v1;
}
v_tag_1181_ = 1;
struct lean_results_1 _res = {v___y_1179_, v_tag_1181_};
return _res;
}
}
v___jp_1118_:
{
lean_object* v___x_1125_; lean_object* v___y_1126_; uint8_t v___y_1127_; 
v___x_1125_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_1116_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode_evalExpr(v___y_1116_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1116_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
else
{
uint8_t v___x_1128_; 
v___x_1128_ = l_Lean_Exception_isInterrupt(v___y_1126_);
if (v___x_1128_ == 0)
{
uint8_t v___x_1129_; 
lean_inc(v___y_1126_);
v___x_1129_ = l_Lean_Exception_isRuntime(v___y_1126_);
if (v___x_1129_ == 0)
{
if (lean_obj_tag(v___y_1126_) == 0)
{
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1116_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
else
{
lean_object* v_id_1130_; uint8_t v___x_1131_; 
v_id_1130_ = lean_ctor_get(v___y_1126_, 0);
v___x_1131_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1125_, v_id_1130_);
if (v___x_1131_ == 0)
{
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1116_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
else
{
lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1144_; 
v_isSharedCheck_1144_ = !lean_is_exclusive(v___y_1126_);
if (v_isSharedCheck_1144_ == 0)
{
lean_object* v_unused_1145_; lean_object* v_unused_1146_; 
v_unused_1145_ = lean_ctor_get(v___y_1126_, 1);
lean_dec(v_unused_1145_);
v_unused_1146_ = lean_ctor_get(v___y_1126_, 0);
lean_dec(v_unused_1146_);
v___x_1133_ = v___y_1126_;
v_isShared_1134_ = v_isSharedCheck_1144_;
goto v_resetjp_1132_;
}
else
{
lean_dec(v___y_1126_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1144_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1139_; 
v___x_1135_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__6);
v___x_1136_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8);
v___x_1137_ = l_Lean_indentExpr(v___y_1116_);
if (v_isShared_1134_ == 0)
{
lean_ctor_set_tag(v___x_1133_, 8);
lean_ctor_set(v___x_1133_, 1, v___x_1137_);
lean_ctor_set(v___x_1133_, 0, v___x_1136_);
v___x_1139_ = v___x_1133_;
goto v_reusejp_1138_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v___x_1136_);
lean_ctor_set(v_reuseFailAlloc_1143_, 1, v___x_1137_);
v___x_1139_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1138_;
}
v_reusejp_1138_:
{
lean_object* v___x_1140_; lean_object* v___y_1141_; uint8_t v___y_1142_; 
v___x_1140_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1139_);
lean_ctor_set(v___x_1140_, 1, v___x_1135_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1140_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
v___y_1141_ = _res.v0;
v___y_1142_ = _res.v1;
}
lean_dec_ref(v___y_1123_);
struct lean_results_1 _res = {v___y_1141_, v___y_1142_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1116_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1116_);
struct lean_results_1 _res = {v___y_1126_, v___y_1127_};
return _res;
}
}
}
v___jp_1147_:
{
lean_object* v___y_1154_; uint8_t v___y_1155_; 
lean_inc(v___y_1116_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_1116_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
if (v___y_1155_ == 0)
{
lean_object* v___y_1156_; uint8_t v___y_1157_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_1154_, v___x_1100_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v___y_1156_ = _res.v0;
v___y_1157_ = _res.v1;
}
lean_dec(v___y_1154_);
if (v___y_1157_ == 0)
{
uint8_t v___x_1158_; 
v___x_1158_ = lean_unbox(v___y_1156_);
lean_dec(v___y_1156_);
if (v___x_1158_ == 0)
{
v___y_1119_ = v___y_1148_;
v___y_1120_ = v___y_1149_;
v___y_1121_ = v___y_1150_;
v___y_1122_ = v___y_1151_;
v___y_1123_ = v___y_1152_;
v___y_1124_ = v___y_1153_;
goto v___jp_1118_;
}
else
{
lean_object* v___y_1159_; uint8_t v___y_1160_; uint8_t v_tag_1161_; 
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1116_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
v_tag_1161_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1161_};
return _res;
}
}
else
{
uint8_t v_tag_1162_; 
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1116_);
v_tag_1162_ = 1;
struct lean_results_1 _res = {v___y_1156_, v_tag_1162_};
return _res;
}
}
else
{
uint8_t v_tag_1163_; 
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1116_);
v_tag_1163_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1163_};
return _res;
}
}
v___jp_1164_:
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; uint8_t v_tag_1176_; 
v___x_1171_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10);
v___x_1172_ = l_Lean_indentExpr(v___y_1116_);
v___x_1173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1171_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1173_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v___y_1174_ = _res.v0;
v___y_1175_ = _res.v1;
}
lean_dec_ref(v___y_1169_);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v___y_1174_, v_tag_1176_};
return _res;
}
}
else
{
uint8_t v_tag_1182_; 
lean_dec_ref_known(v___x_1113_, 3);
v_tag_1182_ = 1;
struct lean_results_1 _res = {v___y_1114_, v_tag_1182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___boxed(lean_object* v_stx_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
lean_object* v_res_1191_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2(v_stx_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
lean_dec(v_a_1185_);
lean_dec_ref(v_a_1184_);
return v_res_1191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1(lean_object* v_stx_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v_toCold_1200_; lean_object* v_currRecDepth_1201_; lean_object* v_ref_1202_; uint16_t v_optionFlags_1203_; uint8_t v_suppressElabErrors_1204_; uint8_t v_checkDeprecated_1205_; uint8_t v_isRecordingDeps_1206_; lean_object* v___x_1207_; lean_object* v_ref_1208_; lean_object* v___x_1209_; lean_object* v___y_1210_; uint8_t v___y_1211_; 
v_toCold_1200_ = lean_ctor_get(v_a_1197_, 0);
v_currRecDepth_1201_ = lean_ctor_get(v_a_1197_, 1);
v_ref_1202_ = lean_ctor_get(v_a_1197_, 2);
v_optionFlags_1203_ = lean_ctor_get_uint16(v_a_1197_, sizeof(void*)*3);
v_suppressElabErrors_1204_ = lean_ctor_get_uint8(v_a_1197_, sizeof(void*)*3 + 2);
v_checkDeprecated_1205_ = lean_ctor_get_uint8(v_a_1197_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1206_ = lean_ctor_get_uint8(v_a_1197_, sizeof(void*)*3 + 4);
v___x_1207_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_1208_ = l_Lean_replaceRef(v_stx_1192_, v_ref_1202_);
lean_inc(v_currRecDepth_1201_);
lean_inc_ref(v_toCold_1200_);
v___x_1209_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1209_, 0, v_toCold_1200_);
lean_ctor_set(v___x_1209_, 1, v_currRecDepth_1201_);
lean_ctor_set(v___x_1209_, 2, v_ref_1208_);
lean_ctor_set_uint16(v___x_1209_, sizeof(void*)*3, v_optionFlags_1203_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*3 + 2, v_suppressElabErrors_1204_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*3 + 3, v_checkDeprecated_1205_);
lean_ctor_set_uint8(v___x_1209_, sizeof(void*)*3 + 4, v_isRecordingDeps_1206_);
lean_inc(v_stx_1192_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode_evalTerm(v_stx_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v___x_1209_, v_a_1198_);
v___y_1210_ = _res.v0;
v___y_1211_ = _res.v1;
}
if (v___y_1211_ == 0)
{
lean_object* v_fst_1212_; uint8_t v_tag_1213_; 
lean_dec_ref_known(v___x_1209_, 3);
lean_dec(v_stx_1192_);
v_fst_1212_ = lean_ctor_get(v___y_1210_, 0);
lean_inc(v_fst_1212_);
lean_dec(v___y_1210_);
v_tag_1213_ = 0;
struct lean_results_1 _res = {v_fst_1212_, v_tag_1213_};
return _res;
}
else
{
lean_object* v___x_1214_; uint8_t v___x_1215_; 
lean_inc(v___y_1210_);
v___x_1214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1214_, 0, v___y_1210_);
v___x_1215_ = l_Lean_Exception_isInterrupt(v___y_1210_);
if (v___x_1215_ == 0)
{
uint8_t v___x_1216_; 
lean_inc(v___y_1210_);
v___x_1216_ = l_Lean_Exception_isRuntime(v___y_1210_);
if (v___x_1216_ == 0)
{
if (lean_obj_tag(v___y_1210_) == 0)
{
lean_dec_ref_known(v___y_1210_, 2);
lean_dec_ref_known(v___x_1209_, 3);
lean_dec(v_stx_1192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1214_);
lean_dec_ref(v___x_1214_);
return _res;
}
else
{
lean_object* v_id_1217_; uint8_t v___x_1218_; 
v_id_1217_ = lean_ctor_get(v___y_1210_, 0);
lean_inc(v_id_1217_);
lean_dec_ref_known(v___y_1210_, 2);
v___x_1218_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1207_, v_id_1217_);
lean_dec(v_id_1217_);
if (v___x_1218_ == 0)
{
lean_dec_ref_known(v___x_1209_, 3);
lean_dec(v_stx_1192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1214_);
lean_dec_ref(v___x_1214_);
return _res;
}
else
{
lean_object* v___y_1219_; uint8_t v___y_1220_; 
lean_dec_ref_known(v___x_1214_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2(v_stx_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_, v___x_1209_, v_a_1198_);
v___y_1219_ = _res.v0;
v___y_1220_ = _res.v1;
}
lean_dec_ref_known(v___x_1209_, 3);
struct lean_results_1 _res = {v___y_1219_, v___y_1220_};
return _res;
}
}
}
else
{
lean_dec(v___y_1210_);
lean_dec_ref_known(v___x_1209_, 3);
lean_dec(v_stx_1192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1214_);
lean_dec_ref(v___x_1214_);
return _res;
}
}
else
{
lean_dec(v___y_1210_);
lean_dec_ref_known(v___x_1209_, 3);
lean_dec(v_stx_1192_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1214_);
lean_dec_ref(v___x_1214_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1___boxed(lean_object* v_stx_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_res_1229_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1(v_stx_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_, v_a_1227_);
v_res_1229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1229_, 0, _res.v0);
}
lean_dec(v_a_1227_);
lean_dec_ref(v_a_1226_);
lean_dec(v_a_1225_);
lean_dec_ref(v_a_1224_);
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
return v_res_1229_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1233_ = lean_box(0);
v___x_1234_ = ((lean_object*)(l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__1));
v___x_1235_ = l_Lean_mkConst(v___x_1234_, v___x_1233_);
return v___x_1235_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_1236_; lean_object* v_ty_x3f_1237_; 
v___x_1236_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2);
v_ty_x3f_1237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_ty_x3f_1237_, 0, v___x_1236_);
return v_ty_x3f_1237_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1238_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__2);
v___x_1239_ = l_Lean_MessageData_ofExpr(v___x_1238_);
return v___x_1239_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1240_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__4);
v___x_1241_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1);
v___x_1242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1242_, 0, v___x_1241_);
lean_ctor_set(v___x_1242_, 1, v___x_1240_);
return v___x_1242_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6(void){
_start:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1243_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_1244_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__5);
v___x_1245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
lean_ctor_set(v___x_1245_, 1, v___x_1243_);
return v___x_1245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0(lean_object* v_stx_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
lean_object* v_ty_x3f_1254_; uint8_t v___x_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v_toCold_1260_; lean_object* v_currRecDepth_1261_; lean_object* v_ref_1262_; uint16_t v_optionFlags_1263_; uint8_t v_suppressElabErrors_1264_; uint8_t v_checkDeprecated_1265_; uint8_t v_isRecordingDeps_1266_; uint8_t v___x_1267_; lean_object* v_ref_1268_; lean_object* v___x_1269_; lean_object* v___y_1270_; uint8_t v___y_1271_; 
v_ty_x3f_1254_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__3);
v___x_1255_ = 1;
v___x_1256_ = lean_box(0);
v___x_1257_ = lean_box(v___x_1255_);
v___x_1258_ = lean_box(v___x_1255_);
lean_inc(v_stx_1246_);
v___x_1259_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_1259_, 0, v_stx_1246_);
lean_closure_set(v___x_1259_, 1, v_ty_x3f_1254_);
lean_closure_set(v___x_1259_, 2, v___x_1257_);
lean_closure_set(v___x_1259_, 3, v___x_1258_);
lean_closure_set(v___x_1259_, 4, v___x_1256_);
v_toCold_1260_ = lean_ctor_get(v_a_1251_, 0);
v_currRecDepth_1261_ = lean_ctor_get(v_a_1251_, 1);
v_ref_1262_ = lean_ctor_get(v_a_1251_, 2);
v_optionFlags_1263_ = lean_ctor_get_uint16(v_a_1251_, sizeof(void*)*3);
v_suppressElabErrors_1264_ = lean_ctor_get_uint8(v_a_1251_, sizeof(void*)*3 + 2);
v_checkDeprecated_1265_ = lean_ctor_get_uint8(v_a_1251_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1266_ = lean_ctor_get_uint8(v_a_1251_, sizeof(void*)*3 + 4);
v___x_1267_ = 1;
v_ref_1268_ = l_Lean_replaceRef(v_stx_1246_, v_ref_1262_);
lean_dec(v_stx_1246_);
lean_inc(v_currRecDepth_1261_);
lean_inc_ref(v_toCold_1260_);
v___x_1269_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1269_, 0, v_toCold_1260_);
lean_ctor_set(v___x_1269_, 1, v_currRecDepth_1261_);
lean_ctor_set(v___x_1269_, 2, v_ref_1268_);
lean_ctor_set_uint16(v___x_1269_, sizeof(void*)*3, v_optionFlags_1263_);
lean_ctor_set_uint8(v___x_1269_, sizeof(void*)*3 + 2, v_suppressElabErrors_1264_);
lean_ctor_set_uint8(v___x_1269_, sizeof(void*)*3 + 3, v_checkDeprecated_1265_);
lean_ctor_set_uint8(v___x_1269_, sizeof(void*)*3 + 4, v_isRecordingDeps_1266_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1259_, v___x_1267_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v___x_1269_, v_a_1252_);
v___y_1270_ = _res.v0;
v___y_1271_ = _res.v1;
}
if (v___y_1271_ == 0)
{
lean_object* v___y_1272_; uint8_t v___y_1273_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1304_; lean_object* v___y_1305_; lean_object* v___y_1306_; lean_object* v___y_1307_; lean_object* v___y_1308_; lean_object* v___y_1309_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; uint8_t v___x_1333_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_1270_, v_a_1250_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
v___x_1333_ = l_Lean_Expr_hasSorry(v___y_1272_);
if (v___x_1333_ == 0)
{
v___y_1304_ = v_a_1247_;
v___y_1305_ = v_a_1248_;
v___y_1306_ = v_a_1249_;
v___y_1307_ = v_a_1250_;
v___y_1308_ = v___x_1269_;
v___y_1309_ = v_a_1252_;
goto v___jp_1303_;
}
else
{
uint8_t v___x_1334_; 
v___x_1334_ = l_Lean_Expr_hasSyntheticSorry(v___y_1272_);
if (v___x_1334_ == 0)
{
v___y_1321_ = v_a_1247_;
v___y_1322_ = v_a_1248_;
v___y_1323_ = v_a_1249_;
v___y_1324_ = v_a_1250_;
v___y_1325_ = v___x_1269_;
v___y_1326_ = v_a_1252_;
goto v___jp_1320_;
}
else
{
lean_object* v___y_1335_; uint8_t v___y_1336_; uint8_t v_tag_1337_; 
lean_dec(v___y_1272_);
lean_dec_ref_known(v___x_1269_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1335_ = _res.v0;
v___y_1336_ = _res.v1;
}
v_tag_1337_ = 1;
struct lean_results_1 _res = {v___y_1335_, v_tag_1337_};
return _res;
}
}
v___jp_1274_:
{
lean_object* v___x_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v___x_1281_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_1272_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v___y_1272_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1272_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
else
{
uint8_t v___x_1284_; 
v___x_1284_ = l_Lean_Exception_isInterrupt(v___y_1282_);
if (v___x_1284_ == 0)
{
uint8_t v___x_1285_; 
lean_inc(v___y_1282_);
v___x_1285_ = l_Lean_Exception_isRuntime(v___y_1282_);
if (v___x_1285_ == 0)
{
if (lean_obj_tag(v___y_1282_) == 0)
{
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1272_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
else
{
lean_object* v_id_1286_; uint8_t v___x_1287_; 
v_id_1286_ = lean_ctor_get(v___y_1282_, 0);
v___x_1287_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1281_, v_id_1286_);
if (v___x_1287_ == 0)
{
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1272_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
else
{
lean_object* v___x_1289_; uint8_t v_isShared_1290_; uint8_t v_isSharedCheck_1300_; 
v_isSharedCheck_1300_ = !lean_is_exclusive(v___y_1282_);
if (v_isSharedCheck_1300_ == 0)
{
lean_object* v_unused_1301_; lean_object* v_unused_1302_; 
v_unused_1301_ = lean_ctor_get(v___y_1282_, 1);
lean_dec(v_unused_1301_);
v_unused_1302_ = lean_ctor_get(v___y_1282_, 0);
lean_dec(v_unused_1302_);
v___x_1289_ = v___y_1282_;
v_isShared_1290_ = v_isSharedCheck_1300_;
goto v_resetjp_1288_;
}
else
{
lean_dec(v___y_1282_);
v___x_1289_ = lean_box(0);
v_isShared_1290_ = v_isSharedCheck_1300_;
goto v_resetjp_1288_;
}
v_resetjp_1288_:
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1295_; 
v___x_1291_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___closed__6);
v___x_1292_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8);
v___x_1293_ = l_Lean_indentExpr(v___y_1272_);
if (v_isShared_1290_ == 0)
{
lean_ctor_set_tag(v___x_1289_, 8);
lean_ctor_set(v___x_1289_, 1, v___x_1293_);
lean_ctor_set(v___x_1289_, 0, v___x_1292_);
v___x_1295_ = v___x_1289_;
goto v_reusejp_1294_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v___x_1293_);
v___x_1295_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1294_;
}
v_reusejp_1294_:
{
lean_object* v___x_1296_; lean_object* v___y_1297_; uint8_t v___y_1298_; 
v___x_1296_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
lean_ctor_set(v___x_1296_, 1, v___x_1291_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1296_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v___y_1297_ = _res.v0;
v___y_1298_ = _res.v1;
}
lean_dec_ref(v___y_1279_);
struct lean_results_1 _res = {v___y_1297_, v___y_1298_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1272_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1272_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
}
}
v___jp_1303_:
{
lean_object* v___y_1310_; uint8_t v___y_1311_; 
lean_inc(v___y_1272_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_1272_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
lean_object* v___y_1312_; uint8_t v___y_1313_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_1310_, v___x_1256_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_);
v___y_1312_ = _res.v0;
v___y_1313_ = _res.v1;
}
lean_dec(v___y_1310_);
if (v___y_1313_ == 0)
{
uint8_t v___x_1314_; 
v___x_1314_ = lean_unbox(v___y_1312_);
lean_dec(v___y_1312_);
if (v___x_1314_ == 0)
{
v___y_1275_ = v___y_1304_;
v___y_1276_ = v___y_1305_;
v___y_1277_ = v___y_1306_;
v___y_1278_ = v___y_1307_;
v___y_1279_ = v___y_1308_;
v___y_1280_ = v___y_1309_;
goto v___jp_1274_;
}
else
{
lean_object* v___y_1315_; uint8_t v___y_1316_; uint8_t v_tag_1317_; 
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1272_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1315_ = _res.v0;
v___y_1316_ = _res.v1;
}
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1315_, v_tag_1317_};
return _res;
}
}
else
{
uint8_t v_tag_1318_; 
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1272_);
v_tag_1318_ = 1;
struct lean_results_1 _res = {v___y_1312_, v_tag_1318_};
return _res;
}
}
else
{
uint8_t v_tag_1319_; 
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1272_);
v_tag_1319_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1319_};
return _res;
}
}
v___jp_1320_:
{
lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; uint8_t v_tag_1332_; 
v___x_1327_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10);
v___x_1328_ = l_Lean_indentExpr(v___y_1272_);
v___x_1329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1329_, 0, v___x_1327_);
lean_ctor_set(v___x_1329_, 1, v___x_1328_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1329_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
lean_dec_ref(v___y_1325_);
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1330_, v_tag_1332_};
return _res;
}
}
else
{
uint8_t v_tag_1338_; 
lean_dec_ref_known(v___x_1269_, 3);
v_tag_1338_ = 1;
struct lean_results_1 _res = {v___y_1270_, v_tag_1338_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0___boxed(lean_object* v_stx_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_){
_start:
{
lean_object* v_res_1347_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0(v_stx_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec_ref(v_a_1340_);
return v_res_1347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(lean_object* v_stx_1348_, lean_object* v_a_1349_, lean_object* v_a_1350_, lean_object* v_a_1351_, lean_object* v_a_1352_, lean_object* v_a_1353_, lean_object* v_a_1354_){
_start:
{
lean_object* v_toCold_1356_; lean_object* v_currRecDepth_1357_; lean_object* v_ref_1358_; uint16_t v_optionFlags_1359_; uint8_t v_suppressElabErrors_1360_; uint8_t v_checkDeprecated_1361_; uint8_t v_isRecordingDeps_1362_; lean_object* v___x_1363_; lean_object* v_ref_1364_; lean_object* v___x_1365_; lean_object* v___y_1366_; uint8_t v___y_1367_; 
v_toCold_1356_ = lean_ctor_get(v_a_1353_, 0);
v_currRecDepth_1357_ = lean_ctor_get(v_a_1353_, 1);
v_ref_1358_ = lean_ctor_get(v_a_1353_, 2);
v_optionFlags_1359_ = lean_ctor_get_uint16(v_a_1353_, sizeof(void*)*3);
v_suppressElabErrors_1360_ = lean_ctor_get_uint8(v_a_1353_, sizeof(void*)*3 + 2);
v_checkDeprecated_1361_ = lean_ctor_get_uint8(v_a_1353_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1362_ = lean_ctor_get_uint8(v_a_1353_, sizeof(void*)*3 + 4);
v___x_1363_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_1364_ = l_Lean_replaceRef(v_stx_1348_, v_ref_1358_);
lean_inc(v_currRecDepth_1357_);
lean_inc_ref(v_toCold_1356_);
v___x_1365_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1365_, 0, v_toCold_1356_);
lean_ctor_set(v___x_1365_, 1, v_currRecDepth_1357_);
lean_ctor_set(v___x_1365_, 2, v_ref_1364_);
lean_ctor_set_uint16(v___x_1365_, sizeof(void*)*3, v_optionFlags_1359_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*3 + 2, v_suppressElabErrors_1360_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*3 + 3, v_checkDeprecated_1361_);
lean_ctor_set_uint8(v___x_1365_, sizeof(void*)*3 + 4, v_isRecordingDeps_1362_);
lean_inc(v_stx_1348_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(v_stx_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v___x_1365_, v_a_1354_);
v___y_1366_ = _res.v0;
v___y_1367_ = _res.v1;
}
if (v___y_1367_ == 0)
{
lean_object* v_fst_1368_; uint8_t v_tag_1369_; 
lean_dec_ref_known(v___x_1365_, 3);
lean_dec(v_stx_1348_);
v_fst_1368_ = lean_ctor_get(v___y_1366_, 0);
lean_inc(v_fst_1368_);
lean_dec(v___y_1366_);
v_tag_1369_ = 0;
struct lean_results_1 _res = {v_fst_1368_, v_tag_1369_};
return _res;
}
else
{
lean_object* v___x_1370_; uint8_t v___x_1371_; 
lean_inc(v___y_1366_);
v___x_1370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1370_, 0, v___y_1366_);
v___x_1371_ = l_Lean_Exception_isInterrupt(v___y_1366_);
if (v___x_1371_ == 0)
{
uint8_t v___x_1372_; 
lean_inc(v___y_1366_);
v___x_1372_ = l_Lean_Exception_isRuntime(v___y_1366_);
if (v___x_1372_ == 0)
{
if (lean_obj_tag(v___y_1366_) == 0)
{
lean_dec_ref_known(v___y_1366_, 2);
lean_dec_ref_known(v___x_1365_, 3);
lean_dec(v_stx_1348_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1370_);
lean_dec_ref(v___x_1370_);
return _res;
}
else
{
lean_object* v_id_1373_; uint8_t v___x_1374_; 
v_id_1373_ = lean_ctor_get(v___y_1366_, 0);
lean_inc(v_id_1373_);
lean_dec_ref_known(v___y_1366_, 2);
v___x_1374_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1363_, v_id_1373_);
lean_dec(v_id_1373_);
if (v___x_1374_ == 0)
{
lean_dec_ref_known(v___x_1365_, 3);
lean_dec(v_stx_1348_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1370_);
lean_dec_ref(v___x_1370_);
return _res;
}
else
{
lean_object* v___y_1375_; uint8_t v___y_1376_; 
lean_dec_ref_known(v___x_1370_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0_spec__0(v_stx_1348_, v_a_1349_, v_a_1350_, v_a_1351_, v_a_1352_, v___x_1365_, v_a_1354_);
v___y_1375_ = _res.v0;
v___y_1376_ = _res.v1;
}
lean_dec_ref_known(v___x_1365_, 3);
struct lean_results_1 _res = {v___y_1375_, v___y_1376_};
return _res;
}
}
}
else
{
lean_dec(v___y_1366_);
lean_dec_ref_known(v___x_1365_, 3);
lean_dec(v_stx_1348_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1370_);
lean_dec_ref(v___x_1370_);
return _res;
}
}
else
{
lean_dec(v___y_1366_);
lean_dec_ref_known(v___x_1365_, 3);
lean_dec(v_stx_1348_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1370_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1370_);
lean_dec_ref(v___x_1370_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_){
_start:
{
lean_object* v_res_1385_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_stx_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_);
v_res_1385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1385_, 0, _res.v0);
}
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec_ref(v_a_1380_);
lean_dec(v_a_1379_);
lean_dec_ref(v_a_1378_);
return v_res_1385_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0(void){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1386_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__1);
v___x_1387_ = l_Lean_MessageData_ofExpr(v___x_1386_);
return v___x_1387_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; 
v___x_1388_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__0);
v___x_1389_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1);
v___x_1390_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1390_, 0, v___x_1389_);
lean_ctor_set(v___x_1390_, 1, v___x_1388_);
return v___x_1390_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2(void){
_start:
{
lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1391_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_1392_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__1);
v___x_1393_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1393_, 0, v___x_1392_);
lean_ctor_set(v___x_1393_, 1, v___x_1391_);
return v___x_1393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3(lean_object* v_stx_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_){
_start:
{
lean_object* v_ty_x3f_1402_; uint8_t v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v_toCold_1408_; lean_object* v_currRecDepth_1409_; lean_object* v_ref_1410_; uint16_t v_optionFlags_1411_; uint8_t v_suppressElabErrors_1412_; uint8_t v_checkDeprecated_1413_; uint8_t v_isRecordingDeps_1414_; uint8_t v___x_1415_; lean_object* v_ref_1416_; lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v_ty_x3f_1402_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig___closed__2);
v___x_1403_ = 1;
v___x_1404_ = lean_box(0);
v___x_1405_ = lean_box(v___x_1403_);
v___x_1406_ = lean_box(v___x_1403_);
lean_inc(v_stx_1394_);
v___x_1407_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_1407_, 0, v_stx_1394_);
lean_closure_set(v___x_1407_, 1, v_ty_x3f_1402_);
lean_closure_set(v___x_1407_, 2, v___x_1405_);
lean_closure_set(v___x_1407_, 3, v___x_1406_);
lean_closure_set(v___x_1407_, 4, v___x_1404_);
v_toCold_1408_ = lean_ctor_get(v_a_1399_, 0);
v_currRecDepth_1409_ = lean_ctor_get(v_a_1399_, 1);
v_ref_1410_ = lean_ctor_get(v_a_1399_, 2);
v_optionFlags_1411_ = lean_ctor_get_uint16(v_a_1399_, sizeof(void*)*3);
v_suppressElabErrors_1412_ = lean_ctor_get_uint8(v_a_1399_, sizeof(void*)*3 + 2);
v_checkDeprecated_1413_ = lean_ctor_get_uint8(v_a_1399_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1414_ = lean_ctor_get_uint8(v_a_1399_, sizeof(void*)*3 + 4);
v___x_1415_ = 1;
v_ref_1416_ = l_Lean_replaceRef(v_stx_1394_, v_ref_1410_);
lean_dec(v_stx_1394_);
lean_inc(v_currRecDepth_1409_);
lean_inc_ref(v_toCold_1408_);
v___x_1417_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1417_, 0, v_toCold_1408_);
lean_ctor_set(v___x_1417_, 1, v_currRecDepth_1409_);
lean_ctor_set(v___x_1417_, 2, v_ref_1416_);
lean_ctor_set_uint16(v___x_1417_, sizeof(void*)*3, v_optionFlags_1411_);
lean_ctor_set_uint8(v___x_1417_, sizeof(void*)*3 + 2, v_suppressElabErrors_1412_);
lean_ctor_set_uint8(v___x_1417_, sizeof(void*)*3 + 3, v_checkDeprecated_1413_);
lean_ctor_set_uint8(v___x_1417_, sizeof(void*)*3 + 4, v_isRecordingDeps_1414_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1407_, v___x_1415_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v___x_1417_, v_a_1400_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___y_1420_; uint8_t v___y_1421_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; uint8_t v___x_1481_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_1418_, v_a_1398_);
v___y_1420_ = _res.v0;
v___y_1421_ = _res.v1;
}
v___x_1481_ = l_Lean_Expr_hasSorry(v___y_1420_);
if (v___x_1481_ == 0)
{
v___y_1452_ = v_a_1395_;
v___y_1453_ = v_a_1396_;
v___y_1454_ = v_a_1397_;
v___y_1455_ = v_a_1398_;
v___y_1456_ = v___x_1417_;
v___y_1457_ = v_a_1400_;
goto v___jp_1451_;
}
else
{
uint8_t v___x_1482_; 
v___x_1482_ = l_Lean_Expr_hasSyntheticSorry(v___y_1420_);
if (v___x_1482_ == 0)
{
v___y_1469_ = v_a_1395_;
v___y_1470_ = v_a_1396_;
v___y_1471_ = v_a_1397_;
v___y_1472_ = v_a_1398_;
v___y_1473_ = v___x_1417_;
v___y_1474_ = v_a_1400_;
goto v___jp_1468_;
}
else
{
lean_object* v___y_1483_; uint8_t v___y_1484_; uint8_t v_tag_1485_; 
lean_dec(v___y_1420_);
lean_dec_ref_known(v___x_1417_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
v_tag_1485_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1485_};
return _res;
}
}
v___jp_1422_:
{
lean_object* v___x_1429_; lean_object* v___y_1430_; uint8_t v___y_1431_; 
v___x_1429_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_1420_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr(v___y_1420_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
v___y_1430_ = _res.v0;
v___y_1431_ = _res.v1;
}
if (v___y_1431_ == 0)
{
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1420_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
else
{
uint8_t v___x_1432_; 
v___x_1432_ = l_Lean_Exception_isInterrupt(v___y_1430_);
if (v___x_1432_ == 0)
{
uint8_t v___x_1433_; 
lean_inc(v___y_1430_);
v___x_1433_ = l_Lean_Exception_isRuntime(v___y_1430_);
if (v___x_1433_ == 0)
{
if (lean_obj_tag(v___y_1430_) == 0)
{
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1420_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
else
{
lean_object* v_id_1434_; uint8_t v___x_1435_; 
v_id_1434_ = lean_ctor_get(v___y_1430_, 0);
v___x_1435_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1429_, v_id_1434_);
if (v___x_1435_ == 0)
{
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1420_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
else
{
lean_object* v___x_1437_; uint8_t v_isShared_1438_; uint8_t v_isSharedCheck_1448_; 
v_isSharedCheck_1448_ = !lean_is_exclusive(v___y_1430_);
if (v_isSharedCheck_1448_ == 0)
{
lean_object* v_unused_1449_; lean_object* v_unused_1450_; 
v_unused_1449_ = lean_ctor_get(v___y_1430_, 1);
lean_dec(v_unused_1449_);
v_unused_1450_ = lean_ctor_get(v___y_1430_, 0);
lean_dec(v_unused_1450_);
v___x_1437_ = v___y_1430_;
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
else
{
lean_dec(v___y_1430_);
v___x_1437_ = lean_box(0);
v_isShared_1438_ = v_isSharedCheck_1448_;
goto v_resetjp_1436_;
}
v_resetjp_1436_:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1443_; 
v___x_1439_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___closed__2);
v___x_1440_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8);
v___x_1441_ = l_Lean_indentExpr(v___y_1420_);
if (v_isShared_1438_ == 0)
{
lean_ctor_set_tag(v___x_1437_, 8);
lean_ctor_set(v___x_1437_, 1, v___x_1441_);
lean_ctor_set(v___x_1437_, 0, v___x_1440_);
v___x_1443_ = v___x_1437_;
goto v_reusejp_1442_;
}
else
{
lean_object* v_reuseFailAlloc_1447_; 
v_reuseFailAlloc_1447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1447_, 0, v___x_1440_);
lean_ctor_set(v_reuseFailAlloc_1447_, 1, v___x_1441_);
v___x_1443_ = v_reuseFailAlloc_1447_;
goto v_reusejp_1442_;
}
v_reusejp_1442_:
{
lean_object* v___x_1444_; lean_object* v___y_1445_; uint8_t v___y_1446_; 
v___x_1444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1444_, 0, v___x_1443_);
lean_ctor_set(v___x_1444_, 1, v___x_1439_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1444_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
lean_dec_ref(v___y_1427_);
struct lean_results_1 _res = {v___y_1445_, v___y_1446_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1420_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1420_);
struct lean_results_1 _res = {v___y_1430_, v___y_1431_};
return _res;
}
}
}
v___jp_1451_:
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
lean_inc(v___y_1420_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_1420_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_object* v___y_1460_; uint8_t v___y_1461_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_1458_, v___x_1404_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
lean_dec(v___y_1458_);
if (v___y_1461_ == 0)
{
uint8_t v___x_1462_; 
v___x_1462_ = lean_unbox(v___y_1460_);
lean_dec(v___y_1460_);
if (v___x_1462_ == 0)
{
v___y_1423_ = v___y_1452_;
v___y_1424_ = v___y_1453_;
v___y_1425_ = v___y_1454_;
v___y_1426_ = v___y_1455_;
v___y_1427_ = v___y_1456_;
v___y_1428_ = v___y_1457_;
goto v___jp_1422_;
}
else
{
lean_object* v___y_1463_; uint8_t v___y_1464_; uint8_t v_tag_1465_; 
lean_dec_ref(v___y_1456_);
lean_dec(v___y_1420_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1463_ = _res.v0;
v___y_1464_ = _res.v1;
}
v_tag_1465_ = 1;
struct lean_results_1 _res = {v___y_1463_, v_tag_1465_};
return _res;
}
}
else
{
uint8_t v_tag_1466_; 
lean_dec_ref(v___y_1456_);
lean_dec(v___y_1420_);
v_tag_1466_ = 1;
struct lean_results_1 _res = {v___y_1460_, v_tag_1466_};
return _res;
}
}
else
{
uint8_t v_tag_1467_; 
lean_dec_ref(v___y_1456_);
lean_dec(v___y_1420_);
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1467_};
return _res;
}
}
v___jp_1468_:
{
lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___y_1478_; uint8_t v___y_1479_; uint8_t v_tag_1480_; 
v___x_1475_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10);
v___x_1476_ = l_Lean_indentExpr(v___y_1420_);
v___x_1477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1475_);
lean_ctor_set(v___x_1477_, 1, v___x_1476_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1477_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
v___y_1478_ = _res.v0;
v___y_1479_ = _res.v1;
}
lean_dec_ref(v___y_1473_);
v_tag_1480_ = 1;
struct lean_results_1 _res = {v___y_1478_, v_tag_1480_};
return _res;
}
}
else
{
uint8_t v_tag_1486_; 
lean_dec_ref_known(v___x_1417_, 3);
v_tag_1486_ = 1;
struct lean_results_1 _res = {v___y_1418_, v_tag_1486_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3___boxed(lean_object* v_stx_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_){
_start:
{
lean_object* v_res_1495_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3(v_stx_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_);
v_res_1495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1495_, 0, _res.v0);
}
lean_dec(v_a_1493_);
lean_dec_ref(v_a_1492_);
lean_dec(v_a_1491_);
lean_dec_ref(v_a_1490_);
lean_dec(v_a_1489_);
lean_dec_ref(v_a_1488_);
return v_res_1495_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1496_; lean_object* v___x_1497_; 
v___x_1496_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak___closed__1);
v___x_1497_ = l_Lean_MessageData_ofExpr(v___x_1496_);
return v___x_1497_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; 
v___x_1498_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__0);
v___x_1499_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1);
v___x_1500_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1500_, 0, v___x_1499_);
lean_ctor_set(v___x_1500_, 1, v___x_1498_);
return v___x_1500_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1501_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_1502_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__1);
v___x_1503_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1502_);
lean_ctor_set(v___x_1503_, 1, v___x_1501_);
return v___x_1503_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4(lean_object* v_stx_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_){
_start:
{
lean_object* v_ty_x3f_1512_; uint8_t v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v_toCold_1518_; lean_object* v_currRecDepth_1519_; lean_object* v_ref_1520_; uint16_t v_optionFlags_1521_; uint8_t v_suppressElabErrors_1522_; uint8_t v_checkDeprecated_1523_; uint8_t v_isRecordingDeps_1524_; uint8_t v___x_1525_; lean_object* v_ref_1526_; lean_object* v___x_1527_; lean_object* v___y_1528_; uint8_t v___y_1529_; 
v_ty_x3f_1512_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak___closed__1);
v___x_1513_ = 1;
v___x_1514_ = lean_box(0);
v___x_1515_ = lean_box(v___x_1513_);
v___x_1516_ = lean_box(v___x_1513_);
lean_inc(v_stx_1504_);
v___x_1517_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_1517_, 0, v_stx_1504_);
lean_closure_set(v___x_1517_, 1, v_ty_x3f_1512_);
lean_closure_set(v___x_1517_, 2, v___x_1515_);
lean_closure_set(v___x_1517_, 3, v___x_1516_);
lean_closure_set(v___x_1517_, 4, v___x_1514_);
v_toCold_1518_ = lean_ctor_get(v_a_1509_, 0);
v_currRecDepth_1519_ = lean_ctor_get(v_a_1509_, 1);
v_ref_1520_ = lean_ctor_get(v_a_1509_, 2);
v_optionFlags_1521_ = lean_ctor_get_uint16(v_a_1509_, sizeof(void*)*3);
v_suppressElabErrors_1522_ = lean_ctor_get_uint8(v_a_1509_, sizeof(void*)*3 + 2);
v_checkDeprecated_1523_ = lean_ctor_get_uint8(v_a_1509_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1524_ = lean_ctor_get_uint8(v_a_1509_, sizeof(void*)*3 + 4);
v___x_1525_ = 1;
v_ref_1526_ = l_Lean_replaceRef(v_stx_1504_, v_ref_1520_);
lean_dec(v_stx_1504_);
lean_inc(v_currRecDepth_1519_);
lean_inc_ref(v_toCold_1518_);
v___x_1527_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1527_, 0, v_toCold_1518_);
lean_ctor_set(v___x_1527_, 1, v_currRecDepth_1519_);
lean_ctor_set(v___x_1527_, 2, v_ref_1526_);
lean_ctor_set_uint16(v___x_1527_, sizeof(void*)*3, v_optionFlags_1521_);
lean_ctor_set_uint8(v___x_1527_, sizeof(void*)*3 + 2, v_suppressElabErrors_1522_);
lean_ctor_set_uint8(v___x_1527_, sizeof(void*)*3 + 3, v_checkDeprecated_1523_);
lean_ctor_set_uint8(v___x_1527_, sizeof(void*)*3 + 4, v_isRecordingDeps_1524_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_1517_, v___x_1525_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v___x_1527_, v_a_1510_);
v___y_1528_ = _res.v0;
v___y_1529_ = _res.v1;
}
if (v___y_1529_ == 0)
{
lean_object* v___y_1530_; uint8_t v___y_1531_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; uint8_t v___x_1591_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_1528_, v_a_1508_);
v___y_1530_ = _res.v0;
v___y_1531_ = _res.v1;
}
v___x_1591_ = l_Lean_Expr_hasSorry(v___y_1530_);
if (v___x_1591_ == 0)
{
v___y_1562_ = v_a_1505_;
v___y_1563_ = v_a_1506_;
v___y_1564_ = v_a_1507_;
v___y_1565_ = v_a_1508_;
v___y_1566_ = v___x_1527_;
v___y_1567_ = v_a_1510_;
goto v___jp_1561_;
}
else
{
uint8_t v___x_1592_; 
v___x_1592_ = l_Lean_Expr_hasSyntheticSorry(v___y_1530_);
if (v___x_1592_ == 0)
{
v___y_1579_ = v_a_1505_;
v___y_1580_ = v_a_1506_;
v___y_1581_ = v_a_1507_;
v___y_1582_ = v_a_1508_;
v___y_1583_ = v___x_1527_;
v___y_1584_ = v_a_1510_;
goto v___jp_1578_;
}
else
{
lean_object* v___y_1593_; uint8_t v___y_1594_; uint8_t v_tag_1595_; 
lean_dec(v___y_1530_);
lean_dec_ref_known(v___x_1527_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
v_tag_1595_ = 1;
struct lean_results_1 _res = {v___y_1593_, v_tag_1595_};
return _res;
}
}
v___jp_1532_:
{
lean_object* v___x_1539_; lean_object* v___y_1540_; uint8_t v___y_1541_; 
v___x_1539_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_1530_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr(v___y_1530_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
v___y_1540_ = _res.v0;
v___y_1541_ = _res.v1;
}
if (v___y_1541_ == 0)
{
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1530_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
else
{
uint8_t v___x_1542_; 
v___x_1542_ = l_Lean_Exception_isInterrupt(v___y_1540_);
if (v___x_1542_ == 0)
{
uint8_t v___x_1543_; 
lean_inc(v___y_1540_);
v___x_1543_ = l_Lean_Exception_isRuntime(v___y_1540_);
if (v___x_1543_ == 0)
{
if (lean_obj_tag(v___y_1540_) == 0)
{
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1530_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
else
{
lean_object* v_id_1544_; uint8_t v___x_1545_; 
v_id_1544_ = lean_ctor_get(v___y_1540_, 0);
v___x_1545_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1539_, v_id_1544_);
if (v___x_1545_ == 0)
{
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1530_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
else
{
lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1558_; 
v_isSharedCheck_1558_ = !lean_is_exclusive(v___y_1540_);
if (v_isSharedCheck_1558_ == 0)
{
lean_object* v_unused_1559_; lean_object* v_unused_1560_; 
v_unused_1559_ = lean_ctor_get(v___y_1540_, 1);
lean_dec(v_unused_1559_);
v_unused_1560_ = lean_ctor_get(v___y_1540_, 0);
lean_dec(v_unused_1560_);
v___x_1547_ = v___y_1540_;
v_isShared_1548_ = v_isSharedCheck_1558_;
goto v_resetjp_1546_;
}
else
{
lean_dec(v___y_1540_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1558_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1553_; 
v___x_1549_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___closed__2);
v___x_1550_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8);
v___x_1551_ = l_Lean_indentExpr(v___y_1530_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set_tag(v___x_1547_, 8);
lean_ctor_set(v___x_1547_, 1, v___x_1551_);
lean_ctor_set(v___x_1547_, 0, v___x_1550_);
v___x_1553_ = v___x_1547_;
goto v_reusejp_1552_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v___x_1550_);
lean_ctor_set(v_reuseFailAlloc_1557_, 1, v___x_1551_);
v___x_1553_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1552_;
}
v_reusejp_1552_:
{
lean_object* v___x_1554_; lean_object* v___y_1555_; uint8_t v___y_1556_; 
v___x_1554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1554_, 0, v___x_1553_);
lean_ctor_set(v___x_1554_, 1, v___x_1549_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1554_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
v___y_1555_ = _res.v0;
v___y_1556_ = _res.v1;
}
lean_dec_ref(v___y_1537_);
struct lean_results_1 _res = {v___y_1555_, v___y_1556_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1530_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1530_);
struct lean_results_1 _res = {v___y_1540_, v___y_1541_};
return _res;
}
}
}
v___jp_1561_:
{
lean_object* v___y_1568_; uint8_t v___y_1569_; 
lean_inc(v___y_1530_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_1530_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
v___y_1568_ = _res.v0;
v___y_1569_ = _res.v1;
}
if (v___y_1569_ == 0)
{
lean_object* v___y_1570_; uint8_t v___y_1571_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_1568_, v___x_1514_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_);
v___y_1570_ = _res.v0;
v___y_1571_ = _res.v1;
}
lean_dec(v___y_1568_);
if (v___y_1571_ == 0)
{
uint8_t v___x_1572_; 
v___x_1572_ = lean_unbox(v___y_1570_);
lean_dec(v___y_1570_);
if (v___x_1572_ == 0)
{
v___y_1533_ = v___y_1562_;
v___y_1534_ = v___y_1563_;
v___y_1535_ = v___y_1564_;
v___y_1536_ = v___y_1565_;
v___y_1537_ = v___y_1566_;
v___y_1538_ = v___y_1567_;
goto v___jp_1532_;
}
else
{
lean_object* v___y_1573_; uint8_t v___y_1574_; uint8_t v_tag_1575_; 
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1530_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_1573_ = _res.v0;
v___y_1574_ = _res.v1;
}
v_tag_1575_ = 1;
struct lean_results_1 _res = {v___y_1573_, v_tag_1575_};
return _res;
}
}
else
{
uint8_t v_tag_1576_; 
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1530_);
v_tag_1576_ = 1;
struct lean_results_1 _res = {v___y_1570_, v_tag_1576_};
return _res;
}
}
else
{
uint8_t v_tag_1577_; 
lean_dec_ref(v___y_1566_);
lean_dec(v___y_1530_);
v_tag_1577_ = 1;
struct lean_results_1 _res = {v___y_1568_, v_tag_1577_};
return _res;
}
}
v___jp_1578_:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___y_1588_; uint8_t v___y_1589_; uint8_t v_tag_1590_; 
v___x_1585_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10);
v___x_1586_ = l_Lean_indentExpr(v___y_1530_);
v___x_1587_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1587_, 0, v___x_1585_);
lean_ctor_set(v___x_1587_, 1, v___x_1586_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_1587_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_);
v___y_1588_ = _res.v0;
v___y_1589_ = _res.v1;
}
lean_dec_ref(v___y_1583_);
v_tag_1590_ = 1;
struct lean_results_1 _res = {v___y_1588_, v_tag_1590_};
return _res;
}
}
else
{
uint8_t v_tag_1596_; 
lean_dec_ref_known(v___x_1527_, 3);
v_tag_1596_ = 1;
struct lean_results_1 _res = {v___y_1528_, v_tag_1596_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4___boxed(lean_object* v_stx_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_){
_start:
{
lean_object* v_res_1605_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4(v_stx_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_);
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
lean_dec(v_a_1603_);
lean_dec_ref(v_a_1602_);
lean_dec(v_a_1601_);
lean_dec_ref(v_a_1600_);
lean_dec(v_a_1599_);
lean_dec_ref(v_a_1598_);
return v_res_1605_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2(lean_object* v_stx_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v_toCold_1614_; lean_object* v_currRecDepth_1615_; lean_object* v_ref_1616_; uint16_t v_optionFlags_1617_; uint8_t v_suppressElabErrors_1618_; uint8_t v_checkDeprecated_1619_; uint8_t v_isRecordingDeps_1620_; lean_object* v___x_1621_; lean_object* v_ref_1622_; lean_object* v___x_1623_; lean_object* v___y_1624_; uint8_t v___y_1625_; 
v_toCold_1614_ = lean_ctor_get(v_a_1611_, 0);
v_currRecDepth_1615_ = lean_ctor_get(v_a_1611_, 1);
v_ref_1616_ = lean_ctor_get(v_a_1611_, 2);
v_optionFlags_1617_ = lean_ctor_get_uint16(v_a_1611_, sizeof(void*)*3);
v_suppressElabErrors_1618_ = lean_ctor_get_uint8(v_a_1611_, sizeof(void*)*3 + 2);
v_checkDeprecated_1619_ = lean_ctor_get_uint8(v_a_1611_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1620_ = lean_ctor_get_uint8(v_a_1611_, sizeof(void*)*3 + 4);
v___x_1621_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v_ref_1622_ = l_Lean_replaceRef(v_stx_1606_, v_ref_1616_);
lean_inc(v_currRecDepth_1615_);
lean_inc_ref(v_toCold_1614_);
v___x_1623_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1623_, 0, v_toCold_1614_);
lean_ctor_set(v___x_1623_, 1, v_currRecDepth_1615_);
lean_ctor_set(v___x_1623_, 2, v_ref_1622_);
lean_ctor_set_uint16(v___x_1623_, sizeof(void*)*3, v_optionFlags_1617_);
lean_ctor_set_uint8(v___x_1623_, sizeof(void*)*3 + 2, v_suppressElabErrors_1618_);
lean_ctor_set_uint8(v___x_1623_, sizeof(void*)*3 + 3, v_checkDeprecated_1619_);
lean_ctor_set_uint8(v___x_1623_, sizeof(void*)*3 + 4, v_isRecordingDeps_1620_);
lean_inc(v_stx_1606_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak_evalTerm(v_stx_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v___x_1623_, v_a_1612_);
v___y_1624_ = _res.v0;
v___y_1625_ = _res.v1;
}
if (v___y_1625_ == 0)
{
lean_object* v_fst_1626_; uint8_t v_tag_1627_; 
lean_dec_ref_known(v___x_1623_, 3);
lean_dec(v_stx_1606_);
v_fst_1626_ = lean_ctor_get(v___y_1624_, 0);
lean_inc(v_fst_1626_);
lean_dec(v___y_1624_);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v_fst_1626_, v_tag_1627_};
return _res;
}
else
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
lean_inc(v___y_1624_);
v___x_1628_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1628_, 0, v___y_1624_);
v___x_1629_ = l_Lean_Exception_isInterrupt(v___y_1624_);
if (v___x_1629_ == 0)
{
uint8_t v___x_1630_; 
lean_inc(v___y_1624_);
v___x_1630_ = l_Lean_Exception_isRuntime(v___y_1624_);
if (v___x_1630_ == 0)
{
if (lean_obj_tag(v___y_1624_) == 0)
{
lean_dec_ref_known(v___y_1624_, 2);
lean_dec_ref_known(v___x_1623_, 3);
lean_dec(v_stx_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1628_);
lean_dec_ref(v___x_1628_);
return _res;
}
else
{
lean_object* v_id_1631_; uint8_t v___x_1632_; 
v_id_1631_ = lean_ctor_get(v___y_1624_, 0);
lean_inc(v_id_1631_);
lean_dec_ref_known(v___y_1624_, 2);
v___x_1632_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1621_, v_id_1631_);
lean_dec(v_id_1631_);
if (v___x_1632_ == 0)
{
lean_dec_ref_known(v___x_1623_, 3);
lean_dec(v_stx_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1628_);
lean_dec_ref(v___x_1628_);
return _res;
}
else
{
lean_object* v___y_1633_; uint8_t v___y_1634_; 
lean_dec_ref_known(v___x_1628_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2_spec__4(v_stx_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v___x_1623_, v_a_1612_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
lean_dec_ref_known(v___x_1623_, 3);
struct lean_results_1 _res = {v___y_1633_, v___y_1634_};
return _res;
}
}
}
else
{
lean_dec(v___y_1624_);
lean_dec_ref_known(v___x_1623_, 3);
lean_dec(v_stx_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1628_);
lean_dec_ref(v___x_1628_);
return _res;
}
}
else
{
lean_dec(v___y_1624_);
lean_dec_ref_known(v___x_1623_, 3);
lean_dec(v_stx_1606_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1628_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1628_);
lean_dec_ref(v___x_1628_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2___boxed(lean_object* v_stx_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2(v_stx_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_);
v_res_1643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1643_, 0, _res.v0);
}
lean_dec(v_a_1641_);
lean_dec_ref(v_a_1640_);
lean_dec(v_a_1639_);
lean_dec_ref(v_a_1638_);
lean_dec(v_a_1637_);
lean_dec_ref(v_a_1636_);
return v_res_1643_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0(lean_object* v_config_1797_, lean_object* v_item_1798_, lean_object* v___y_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
lean_object* v_item_1807_; lean_object* v___x_1811_; lean_object* v___y_1812_; uint8_t v___y_1813_; 
v___x_1811_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_1798_, v___x_1811_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1812_ = _res.v0;
v___y_1813_ = _res.v1;
}
if (v___y_1813_ == 0)
{
uint8_t v___x_1814_; 
lean_dec(v___y_1812_);
v___x_1814_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_1798_);
if (v___x_1814_ == 0)
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; uint8_t v___x_1818_; 
v___x_1815_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_1798_);
lean_inc_ref(v_item_1798_);
v___x_1816_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_1798_);
v___x_1817_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1));
v___x_1818_ = lean_string_dec_lt(v___x_1815_, v___x_1817_);
if (v___x_1818_ == 0)
{
lean_object* v___x_1819_; uint8_t v___x_1820_; 
v___x_1819_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2));
v___x_1820_ = lean_string_dec_lt(v___x_1815_, v___x_1819_);
if (v___x_1820_ == 0)
{
uint8_t v___x_1821_; 
v___x_1821_ = lean_string_dec_eq(v___x_1815_, v___x_1819_);
if (v___x_1821_ == 0)
{
lean_object* v___x_1822_; uint8_t v___x_1823_; 
v___x_1822_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3));
v___x_1823_ = lean_string_dec_eq(v___x_1815_, v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; uint8_t v___x_1825_; 
v___x_1824_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4));
v___x_1825_ = lean_string_dec_eq(v___x_1815_, v___x_1824_);
if (v___x_1825_ == 0)
{
lean_object* v___x_1826_; uint8_t v___x_1827_; 
v___x_1826_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5));
v___x_1827_ = lean_string_dec_eq(v___x_1815_, v___x_1826_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; uint8_t v___x_1829_; 
v___x_1828_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_));
v___x_1829_ = lean_string_dec_eq(v___x_1815_, v___x_1828_);
lean_dec_ref(v___x_1815_);
if (v___x_1829_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_1830_; lean_object* v___y_1831_; uint8_t v___y_1832_; 
v___x_1830_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_1830_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
uint8_t v___x_1833_; 
lean_dec(v___y_1831_);
v___x_1833_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_1833_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_1834_; uint8_t v___y_1835_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
if (v___y_1835_ == 0)
{
lean_object* v_timeout_1836_; uint8_t v_trimProofs_1837_; uint8_t v_binaryProofs_1838_; uint8_t v_acNf_1839_; uint8_t v_andFlattening_1840_; uint8_t v_embeddedConstraintSubst_1841_; uint8_t v_structures_1842_; uint8_t v_fixedInt_1843_; uint8_t v_enums_1844_; uint8_t v_graphviz_1845_; lean_object* v_maxSteps_1846_; uint8_t v_shortCircuit_1847_; uint8_t v_solverMode_1848_; lean_object* v_cegarRounds_1849_; uint8_t v_epr_1850_; uint8_t v_eprSymBreak_1851_; uint8_t v_eprProjections_1852_; uint8_t v_eprRepairStratification_1853_; lean_object* v___x_1855_; uint8_t v_isShared_1856_; uint8_t v_isSharedCheck_1862_; 
v_timeout_1836_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_1837_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_1838_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_1839_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_1840_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1841_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_1842_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_1843_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_1844_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_1845_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_1846_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_1847_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_1848_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_cegarRounds_1849_ = lean_ctor_get(v_config_1797_, 2);
v_epr_1850_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_1851_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_1852_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1853_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_1862_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1855_ = v_config_1797_;
v_isShared_1856_ = v_isSharedCheck_1862_;
goto v_resetjp_1854_;
}
else
{
lean_inc(v_cegarRounds_1849_);
lean_inc(v_maxSteps_1846_);
lean_inc(v_timeout_1836_);
lean_dec(v_config_1797_);
v___x_1855_ = lean_box(0);
v_isShared_1856_ = v_isSharedCheck_1862_;
goto v_resetjp_1854_;
}
v_resetjp_1854_:
{
lean_object* v___x_1858_; 
if (v_isShared_1856_ == 0)
{
v___x_1858_ = v___x_1855_;
goto v_reusejp_1857_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_timeout_1836_);
lean_ctor_set(v_reuseFailAlloc_1861_, 1, v_maxSteps_1846_);
lean_ctor_set(v_reuseFailAlloc_1861_, 2, v_cegarRounds_1849_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3, v_trimProofs_1837_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 1, v_binaryProofs_1838_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 2, v_acNf_1839_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 3, v_andFlattening_1840_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1841_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 5, v_structures_1842_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 6, v_fixedInt_1843_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 7, v_enums_1844_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 8, v_graphviz_1845_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 9, v_shortCircuit_1847_);
lean_ctor_set_uint8(v_reuseFailAlloc_1861_, sizeof(void*)*3 + 10, v_solverMode_1848_);
v___x_1858_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1857_;
}
v_reusejp_1857_:
{
uint8_t v___x_1859_; uint8_t v_tag_1860_; 
v___x_1859_ = lean_unbox(v___y_1834_);
lean_dec(v___y_1834_);
lean_ctor_set_uint8(v___x_1858_, sizeof(void*)*3 + 11, v___x_1859_);
lean_ctor_set_uint8(v___x_1858_, sizeof(void*)*3 + 12, v_epr_1850_);
lean_ctor_set_uint8(v___x_1858_, sizeof(void*)*3 + 13, v_eprSymBreak_1851_);
lean_ctor_set_uint8(v___x_1858_, sizeof(void*)*3 + 14, v_eprProjections_1852_);
lean_ctor_set_uint8(v___x_1858_, sizeof(void*)*3 + 15, v_eprRepairStratification_1853_);
v_tag_1860_ = 0;
struct lean_results_1 _res = {v___x_1858_, v_tag_1860_};
return _res;
}
}
}
else
{
uint8_t v_tag_1863_; 
lean_dec_ref(v_config_1797_);
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1834_, v_tag_1863_};
return _res;
}
}
}
else
{
uint8_t v_tag_1864_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___y_1831_, v_tag_1864_};
return _res;
}
}
}
else
{
lean_object* v___x_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
lean_dec_ref(v___x_1815_);
v___x_1865_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_1865_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
if (v___y_1867_ == 0)
{
uint8_t v___x_1868_; 
lean_dec(v___y_1866_);
v___x_1868_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_1868_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_1869_; uint8_t v___y_1870_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1869_ = _res.v0;
v___y_1870_ = _res.v1;
}
if (v___y_1870_ == 0)
{
lean_object* v_timeout_1871_; uint8_t v_binaryProofs_1872_; uint8_t v_acNf_1873_; uint8_t v_andFlattening_1874_; uint8_t v_embeddedConstraintSubst_1875_; uint8_t v_structures_1876_; uint8_t v_fixedInt_1877_; uint8_t v_enums_1878_; uint8_t v_graphviz_1879_; lean_object* v_maxSteps_1880_; uint8_t v_shortCircuit_1881_; uint8_t v_solverMode_1882_; uint8_t v_uf_1883_; lean_object* v_cegarRounds_1884_; uint8_t v_epr_1885_; uint8_t v_eprSymBreak_1886_; uint8_t v_eprProjections_1887_; uint8_t v_eprRepairStratification_1888_; lean_object* v___x_1890_; uint8_t v_isShared_1891_; uint8_t v_isSharedCheck_1897_; 
v_timeout_1871_ = lean_ctor_get(v_config_1797_, 0);
v_binaryProofs_1872_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_1873_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_1874_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1875_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_1876_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_1877_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_1878_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_1879_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_1880_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_1881_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_1882_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_1883_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_1884_ = lean_ctor_get(v_config_1797_, 2);
v_epr_1885_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_1886_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_1887_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1888_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_1897_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_1897_ == 0)
{
v___x_1890_ = v_config_1797_;
v_isShared_1891_ = v_isSharedCheck_1897_;
goto v_resetjp_1889_;
}
else
{
lean_inc(v_cegarRounds_1884_);
lean_inc(v_maxSteps_1880_);
lean_inc(v_timeout_1871_);
lean_dec(v_config_1797_);
v___x_1890_ = lean_box(0);
v_isShared_1891_ = v_isSharedCheck_1897_;
goto v_resetjp_1889_;
}
v_resetjp_1889_:
{
lean_object* v___x_1893_; 
if (v_isShared_1891_ == 0)
{
v___x_1893_ = v___x_1890_;
goto v_reusejp_1892_;
}
else
{
lean_object* v_reuseFailAlloc_1896_; 
v_reuseFailAlloc_1896_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1896_, 0, v_timeout_1871_);
lean_ctor_set(v_reuseFailAlloc_1896_, 1, v_maxSteps_1880_);
lean_ctor_set(v_reuseFailAlloc_1896_, 2, v_cegarRounds_1884_);
v___x_1893_ = v_reuseFailAlloc_1896_;
goto v_reusejp_1892_;
}
v_reusejp_1892_:
{
uint8_t v___x_1894_; uint8_t v_tag_1895_; 
v___x_1894_ = lean_unbox(v___y_1869_);
lean_dec(v___y_1869_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3, v___x_1894_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 1, v_binaryProofs_1872_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 2, v_acNf_1873_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 3, v_andFlattening_1874_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1875_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 5, v_structures_1876_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 6, v_fixedInt_1877_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 7, v_enums_1878_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 8, v_graphviz_1879_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 9, v_shortCircuit_1881_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 10, v_solverMode_1882_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 11, v_uf_1883_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 12, v_epr_1885_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 13, v_eprSymBreak_1886_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 14, v_eprProjections_1887_);
lean_ctor_set_uint8(v___x_1893_, sizeof(void*)*3 + 15, v_eprRepairStratification_1888_);
v_tag_1895_ = 0;
struct lean_results_1 _res = {v___x_1893_, v_tag_1895_};
return _res;
}
}
}
else
{
uint8_t v_tag_1898_; 
lean_dec_ref(v_config_1797_);
v_tag_1898_ = 1;
struct lean_results_1 _res = {v___y_1869_, v_tag_1898_};
return _res;
}
}
}
else
{
uint8_t v_tag_1899_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v___y_1866_, v_tag_1899_};
return _res;
}
}
}
else
{
lean_object* v___x_1900_; lean_object* v___y_1901_; uint8_t v___y_1902_; 
lean_dec_ref(v___x_1815_);
v___x_1900_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_1900_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1901_ = _res.v0;
v___y_1902_ = _res.v1;
}
if (v___y_1902_ == 0)
{
uint8_t v___x_1903_; 
lean_dec(v___y_1901_);
v___x_1903_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_1903_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_1904_; uint8_t v___y_1905_; 
lean_dec_ref(v___x_1816_);
lean_inc_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1904_ = _res.v0;
v___y_1905_ = _res.v1;
}
if (v___y_1905_ == 0)
{
lean_object* v_value_1906_; lean_object* v___y_1907_; uint8_t v___y_1908_; 
lean_dec(v___y_1904_);
v_value_1906_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_1906_);
lean_dec_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_1906_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1907_ = _res.v0;
v___y_1908_ = _res.v1;
}
if (v___y_1908_ == 0)
{
uint8_t v_trimProofs_1909_; uint8_t v_binaryProofs_1910_; uint8_t v_acNf_1911_; uint8_t v_andFlattening_1912_; uint8_t v_embeddedConstraintSubst_1913_; uint8_t v_structures_1914_; uint8_t v_fixedInt_1915_; uint8_t v_enums_1916_; uint8_t v_graphviz_1917_; lean_object* v_maxSteps_1918_; uint8_t v_shortCircuit_1919_; uint8_t v_solverMode_1920_; uint8_t v_uf_1921_; lean_object* v_cegarRounds_1922_; uint8_t v_epr_1923_; uint8_t v_eprSymBreak_1924_; uint8_t v_eprProjections_1925_; uint8_t v_eprRepairStratification_1926_; lean_object* v___x_1928_; uint8_t v_isShared_1929_; uint8_t v_isSharedCheck_1934_; 
v_trimProofs_1909_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_1910_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_1911_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_1912_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1913_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_1914_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_1915_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_1916_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_1917_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_1918_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_1919_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_1920_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_1921_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_1922_ = lean_ctor_get(v_config_1797_, 2);
v_epr_1923_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_1924_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_1925_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1926_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_1934_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_1934_ == 0)
{
lean_object* v_unused_1935_; 
v_unused_1935_ = lean_ctor_get(v_config_1797_, 0);
lean_dec(v_unused_1935_);
v___x_1928_ = v_config_1797_;
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
else
{
lean_inc(v_cegarRounds_1922_);
lean_inc(v_maxSteps_1918_);
lean_dec(v_config_1797_);
v___x_1928_ = lean_box(0);
v_isShared_1929_ = v_isSharedCheck_1934_;
goto v_resetjp_1927_;
}
v_resetjp_1927_:
{
lean_object* v___x_1931_; 
if (v_isShared_1929_ == 0)
{
lean_ctor_set(v___x_1928_, 0, v___y_1907_);
v___x_1931_ = v___x_1928_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v___y_1907_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v_maxSteps_1918_);
lean_ctor_set(v_reuseFailAlloc_1933_, 2, v_cegarRounds_1922_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3, v_trimProofs_1909_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 1, v_binaryProofs_1910_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 2, v_acNf_1911_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 3, v_andFlattening_1912_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1913_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 5, v_structures_1914_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 6, v_fixedInt_1915_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 7, v_enums_1916_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 8, v_graphviz_1917_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 9, v_shortCircuit_1919_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 10, v_solverMode_1920_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 11, v_uf_1921_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 12, v_epr_1923_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 13, v_eprSymBreak_1924_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 14, v_eprProjections_1925_);
lean_ctor_set_uint8(v_reuseFailAlloc_1933_, sizeof(void*)*3 + 15, v_eprRepairStratification_1926_);
v___x_1931_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
uint8_t v_tag_1932_; 
v_tag_1932_ = 0;
struct lean_results_1 _res = {v___x_1931_, v_tag_1932_};
return _res;
}
}
}
else
{
uint8_t v_tag_1936_; 
lean_dec_ref(v_config_1797_);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___y_1907_, v_tag_1936_};
return _res;
}
}
else
{
uint8_t v_tag_1937_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1904_, v_tag_1937_};
return _res;
}
}
}
else
{
uint8_t v_tag_1938_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_1938_ = 1;
struct lean_results_1 _res = {v___y_1901_, v_tag_1938_};
return _res;
}
}
}
else
{
lean_object* v___x_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
lean_dec_ref(v___x_1815_);
v___x_1939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_1939_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
uint8_t v___x_1942_; 
lean_dec(v___y_1940_);
v___x_1942_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_1942_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_1943_; uint8_t v___y_1944_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1943_ = _res.v0;
v___y_1944_ = _res.v1;
}
if (v___y_1944_ == 0)
{
lean_object* v_timeout_1945_; uint8_t v_trimProofs_1946_; uint8_t v_binaryProofs_1947_; uint8_t v_acNf_1948_; uint8_t v_andFlattening_1949_; uint8_t v_embeddedConstraintSubst_1950_; uint8_t v_fixedInt_1951_; uint8_t v_enums_1952_; uint8_t v_graphviz_1953_; lean_object* v_maxSteps_1954_; uint8_t v_shortCircuit_1955_; uint8_t v_solverMode_1956_; uint8_t v_uf_1957_; lean_object* v_cegarRounds_1958_; uint8_t v_epr_1959_; uint8_t v_eprSymBreak_1960_; uint8_t v_eprProjections_1961_; uint8_t v_eprRepairStratification_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1971_; 
v_timeout_1945_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_1946_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_1947_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_1948_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_1949_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1950_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_fixedInt_1951_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_1952_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_1953_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_1954_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_1955_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_1956_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_1957_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_1958_ = lean_ctor_get(v_config_1797_, 2);
v_epr_1959_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_1960_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_1961_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_1962_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_1971_ == 0)
{
v___x_1964_ = v_config_1797_;
v_isShared_1965_ = v_isSharedCheck_1971_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_cegarRounds_1958_);
lean_inc(v_maxSteps_1954_);
lean_inc(v_timeout_1945_);
lean_dec(v_config_1797_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1971_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
lean_object* v___x_1967_; 
if (v_isShared_1965_ == 0)
{
v___x_1967_ = v___x_1964_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v_timeout_1945_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v_maxSteps_1954_);
lean_ctor_set(v_reuseFailAlloc_1970_, 2, v_cegarRounds_1958_);
lean_ctor_set_uint8(v_reuseFailAlloc_1970_, sizeof(void*)*3, v_trimProofs_1946_);
lean_ctor_set_uint8(v_reuseFailAlloc_1970_, sizeof(void*)*3 + 1, v_binaryProofs_1947_);
lean_ctor_set_uint8(v_reuseFailAlloc_1970_, sizeof(void*)*3 + 2, v_acNf_1948_);
lean_ctor_set_uint8(v_reuseFailAlloc_1970_, sizeof(void*)*3 + 3, v_andFlattening_1949_);
lean_ctor_set_uint8(v_reuseFailAlloc_1970_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1950_);
v___x_1967_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
uint8_t v___x_1968_; uint8_t v_tag_1969_; 
v___x_1968_ = lean_unbox(v___y_1943_);
lean_dec(v___y_1943_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 5, v___x_1968_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 6, v_fixedInt_1951_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 7, v_enums_1952_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 8, v_graphviz_1953_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 9, v_shortCircuit_1955_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 10, v_solverMode_1956_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 11, v_uf_1957_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 12, v_epr_1959_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 13, v_eprSymBreak_1960_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 14, v_eprProjections_1961_);
lean_ctor_set_uint8(v___x_1967_, sizeof(void*)*3 + 15, v_eprRepairStratification_1962_);
v_tag_1969_ = 0;
struct lean_results_1 _res = {v___x_1967_, v_tag_1969_};
return _res;
}
}
}
else
{
uint8_t v_tag_1972_; 
lean_dec_ref(v_config_1797_);
v_tag_1972_ = 1;
struct lean_results_1 _res = {v___y_1943_, v_tag_1972_};
return _res;
}
}
}
else
{
uint8_t v_tag_1973_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_1973_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1973_};
return _res;
}
}
}
else
{
lean_object* v___x_1974_; lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_dec_ref(v___x_1815_);
v___x_1974_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_1974_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
uint8_t v___x_1977_; 
lean_dec(v___y_1975_);
v___x_1977_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_1977_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_1978_; uint8_t v___y_1979_; 
lean_dec_ref(v___x_1816_);
lean_inc_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
if (v___y_1979_ == 0)
{
lean_object* v_value_1980_; lean_object* v___y_1981_; uint8_t v___y_1982_; 
lean_dec(v___y_1978_);
v_value_1980_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_1980_);
lean_dec_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1(v_value_1980_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1981_ = _res.v0;
v___y_1982_ = _res.v1;
}
if (v___y_1982_ == 0)
{
lean_object* v_timeout_1983_; uint8_t v_trimProofs_1984_; uint8_t v_binaryProofs_1985_; uint8_t v_acNf_1986_; uint8_t v_andFlattening_1987_; uint8_t v_embeddedConstraintSubst_1988_; uint8_t v_structures_1989_; uint8_t v_fixedInt_1990_; uint8_t v_enums_1991_; uint8_t v_graphviz_1992_; lean_object* v_maxSteps_1993_; uint8_t v_shortCircuit_1994_; uint8_t v_uf_1995_; lean_object* v_cegarRounds_1996_; uint8_t v_epr_1997_; uint8_t v_eprSymBreak_1998_; uint8_t v_eprProjections_1999_; uint8_t v_eprRepairStratification_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2009_; 
v_timeout_1983_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_1984_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_1985_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_1986_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_1987_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_1988_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_1989_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_1990_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_1991_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_1992_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_1993_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_1994_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_uf_1995_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_1996_ = lean_ctor_get(v_config_1797_, 2);
v_epr_1997_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_1998_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_1999_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2000_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2009_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2009_ == 0)
{
v___x_2002_ = v_config_1797_;
v_isShared_2003_ = v_isSharedCheck_2009_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_cegarRounds_1996_);
lean_inc(v_maxSteps_1993_);
lean_inc(v_timeout_1983_);
lean_dec(v_config_1797_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2009_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___x_2005_; 
if (v_isShared_2003_ == 0)
{
v___x_2005_ = v___x_2002_;
goto v_reusejp_2004_;
}
else
{
lean_object* v_reuseFailAlloc_2008_; 
v_reuseFailAlloc_2008_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2008_, 0, v_timeout_1983_);
lean_ctor_set(v_reuseFailAlloc_2008_, 1, v_maxSteps_1993_);
lean_ctor_set(v_reuseFailAlloc_2008_, 2, v_cegarRounds_1996_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3, v_trimProofs_1984_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 1, v_binaryProofs_1985_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 2, v_acNf_1986_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 3, v_andFlattening_1987_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_1988_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 5, v_structures_1989_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 6, v_fixedInt_1990_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 7, v_enums_1991_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 8, v_graphviz_1992_);
lean_ctor_set_uint8(v_reuseFailAlloc_2008_, sizeof(void*)*3 + 9, v_shortCircuit_1994_);
v___x_2005_ = v_reuseFailAlloc_2008_;
goto v_reusejp_2004_;
}
v_reusejp_2004_:
{
uint8_t v___x_2006_; uint8_t v_tag_2007_; 
v___x_2006_ = lean_unbox(v___y_1981_);
lean_dec(v___y_1981_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 10, v___x_2006_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 11, v_uf_1995_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 12, v_epr_1997_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 13, v_eprSymBreak_1998_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 14, v_eprProjections_1999_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*3 + 15, v_eprRepairStratification_2000_);
v_tag_2007_ = 0;
struct lean_results_1 _res = {v___x_2005_, v_tag_2007_};
return _res;
}
}
}
else
{
uint8_t v_tag_2010_; 
lean_dec_ref(v_config_1797_);
v_tag_2010_ = 1;
struct lean_results_1 _res = {v___y_1981_, v_tag_2010_};
return _res;
}
}
else
{
uint8_t v_tag_2011_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2011_ = 1;
struct lean_results_1 _res = {v___y_1978_, v_tag_2011_};
return _res;
}
}
}
else
{
uint8_t v_tag_2012_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2012_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_2012_};
return _res;
}
}
}
else
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_string_dec_eq(v___x_1815_, v___x_1817_);
if (v___x_2013_ == 0)
{
lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_2014_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11));
v___x_2015_ = lean_string_dec_eq(v___x_1815_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; uint8_t v___x_2017_; 
v___x_2016_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12));
v___x_2017_ = lean_string_dec_eq(v___x_1815_, v___x_2016_);
if (v___x_2017_ == 0)
{
lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2018_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13));
v___x_2019_ = lean_string_dec_eq(v___x_1815_, v___x_2018_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; uint8_t v___x_2021_; 
v___x_2020_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14));
v___x_2021_ = lean_string_dec_eq(v___x_1815_, v___x_2020_);
lean_dec_ref(v___x_1815_);
if (v___x_2021_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_2022_; lean_object* v___y_2023_; uint8_t v___y_2024_; 
v___x_2022_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2022_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
uint8_t v___x_2025_; 
lean_dec(v___y_2023_);
v___x_2025_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2025_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2026_; uint8_t v___y_2027_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2026_ = _res.v0;
v___y_2027_ = _res.v1;
}
if (v___y_2027_ == 0)
{
lean_object* v_timeout_2028_; uint8_t v_trimProofs_2029_; uint8_t v_binaryProofs_2030_; uint8_t v_acNf_2031_; uint8_t v_andFlattening_2032_; uint8_t v_embeddedConstraintSubst_2033_; uint8_t v_structures_2034_; uint8_t v_fixedInt_2035_; uint8_t v_enums_2036_; uint8_t v_graphviz_2037_; lean_object* v_maxSteps_2038_; uint8_t v_solverMode_2039_; uint8_t v_uf_2040_; lean_object* v_cegarRounds_2041_; uint8_t v_epr_2042_; uint8_t v_eprSymBreak_2043_; uint8_t v_eprProjections_2044_; uint8_t v_eprRepairStratification_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2054_; 
v_timeout_2028_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2029_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2030_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2031_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2032_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2033_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2034_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2035_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2036_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2037_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2038_ = lean_ctor_get(v_config_1797_, 1);
v_solverMode_2039_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2040_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2041_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2042_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2043_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2044_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2045_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2054_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2054_ == 0)
{
v___x_2047_ = v_config_1797_;
v_isShared_2048_ = v_isSharedCheck_2054_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_cegarRounds_2041_);
lean_inc(v_maxSteps_2038_);
lean_inc(v_timeout_2028_);
lean_dec(v_config_1797_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2054_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v___x_2050_; 
if (v_isShared_2048_ == 0)
{
v___x_2050_ = v___x_2047_;
goto v_reusejp_2049_;
}
else
{
lean_object* v_reuseFailAlloc_2053_; 
v_reuseFailAlloc_2053_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2053_, 0, v_timeout_2028_);
lean_ctor_set(v_reuseFailAlloc_2053_, 1, v_maxSteps_2038_);
lean_ctor_set(v_reuseFailAlloc_2053_, 2, v_cegarRounds_2041_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3, v_trimProofs_2029_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 1, v_binaryProofs_2030_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 2, v_acNf_2031_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 3, v_andFlattening_2032_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2033_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 5, v_structures_2034_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 6, v_fixedInt_2035_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 7, v_enums_2036_);
lean_ctor_set_uint8(v_reuseFailAlloc_2053_, sizeof(void*)*3 + 8, v_graphviz_2037_);
v___x_2050_ = v_reuseFailAlloc_2053_;
goto v_reusejp_2049_;
}
v_reusejp_2049_:
{
uint8_t v___x_2051_; uint8_t v_tag_2052_; 
v___x_2051_ = lean_unbox(v___y_2026_);
lean_dec(v___y_2026_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 9, v___x_2051_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 10, v_solverMode_2039_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 11, v_uf_2040_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 12, v_epr_2042_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 13, v_eprSymBreak_2043_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 14, v_eprProjections_2044_);
lean_ctor_set_uint8(v___x_2050_, sizeof(void*)*3 + 15, v_eprRepairStratification_2045_);
v_tag_2052_ = 0;
struct lean_results_1 _res = {v___x_2050_, v_tag_2052_};
return _res;
}
}
}
else
{
uint8_t v_tag_2055_; 
lean_dec_ref(v_config_1797_);
v_tag_2055_ = 1;
struct lean_results_1 _res = {v___y_2026_, v_tag_2055_};
return _res;
}
}
}
else
{
uint8_t v_tag_2056_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2056_ = 1;
struct lean_results_1 _res = {v___y_2023_, v_tag_2056_};
return _res;
}
}
}
else
{
lean_object* v___x_2057_; lean_object* v___y_2058_; uint8_t v___y_2059_; 
lean_dec_ref(v___x_1815_);
v___x_2057_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2057_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2058_ = _res.v0;
v___y_2059_ = _res.v1;
}
if (v___y_2059_ == 0)
{
uint8_t v___x_2060_; 
lean_dec(v___y_2058_);
v___x_2060_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2060_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2061_; uint8_t v___y_2062_; 
lean_dec_ref(v___x_1816_);
lean_inc_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2061_ = _res.v0;
v___y_2062_ = _res.v1;
}
if (v___y_2062_ == 0)
{
lean_object* v_value_2063_; lean_object* v___y_2064_; uint8_t v___y_2065_; 
lean_dec(v___y_2061_);
v_value_2063_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_2063_);
lean_dec_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_2063_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
lean_object* v_timeout_2066_; uint8_t v_trimProofs_2067_; uint8_t v_binaryProofs_2068_; uint8_t v_acNf_2069_; uint8_t v_andFlattening_2070_; uint8_t v_embeddedConstraintSubst_2071_; uint8_t v_structures_2072_; uint8_t v_fixedInt_2073_; uint8_t v_enums_2074_; uint8_t v_graphviz_2075_; uint8_t v_shortCircuit_2076_; uint8_t v_solverMode_2077_; uint8_t v_uf_2078_; lean_object* v_cegarRounds_2079_; uint8_t v_epr_2080_; uint8_t v_eprSymBreak_2081_; uint8_t v_eprProjections_2082_; uint8_t v_eprRepairStratification_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2091_; 
v_timeout_2066_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2067_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2068_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2069_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2070_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2071_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2072_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2073_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2074_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2075_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_shortCircuit_2076_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2077_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2078_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2079_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2080_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2081_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2082_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2083_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2091_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2091_ == 0)
{
lean_object* v_unused_2092_; 
v_unused_2092_ = lean_ctor_get(v_config_1797_, 1);
lean_dec(v_unused_2092_);
v___x_2085_ = v_config_1797_;
v_isShared_2086_ = v_isSharedCheck_2091_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_cegarRounds_2079_);
lean_inc(v_timeout_2066_);
lean_dec(v_config_1797_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2091_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v___x_2088_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 1, v___y_2064_);
v___x_2088_ = v___x_2085_;
goto v_reusejp_2087_;
}
else
{
lean_object* v_reuseFailAlloc_2090_; 
v_reuseFailAlloc_2090_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2090_, 0, v_timeout_2066_);
lean_ctor_set(v_reuseFailAlloc_2090_, 1, v___y_2064_);
lean_ctor_set(v_reuseFailAlloc_2090_, 2, v_cegarRounds_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3, v_trimProofs_2067_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 1, v_binaryProofs_2068_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 2, v_acNf_2069_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 3, v_andFlattening_2070_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2071_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 5, v_structures_2072_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 6, v_fixedInt_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 7, v_enums_2074_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 8, v_graphviz_2075_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 9, v_shortCircuit_2076_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 10, v_solverMode_2077_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 11, v_uf_2078_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 12, v_epr_2080_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 13, v_eprSymBreak_2081_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 14, v_eprProjections_2082_);
lean_ctor_set_uint8(v_reuseFailAlloc_2090_, sizeof(void*)*3 + 15, v_eprRepairStratification_2083_);
v___x_2088_ = v_reuseFailAlloc_2090_;
goto v_reusejp_2087_;
}
v_reusejp_2087_:
{
uint8_t v_tag_2089_; 
v_tag_2089_ = 0;
struct lean_results_1 _res = {v___x_2088_, v_tag_2089_};
return _res;
}
}
}
else
{
uint8_t v_tag_2093_; 
lean_dec_ref(v_config_1797_);
v_tag_2093_ = 1;
struct lean_results_1 _res = {v___y_2064_, v_tag_2093_};
return _res;
}
}
else
{
uint8_t v_tag_2094_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2094_ = 1;
struct lean_results_1 _res = {v___y_2061_, v_tag_2094_};
return _res;
}
}
}
else
{
uint8_t v_tag_2095_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2095_ = 1;
struct lean_results_1 _res = {v___y_2058_, v_tag_2095_};
return _res;
}
}
}
else
{
lean_object* v___x_2096_; lean_object* v___y_2097_; uint8_t v___y_2098_; 
lean_dec_ref(v___x_1815_);
v___x_2096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2096_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2097_ = _res.v0;
v___y_2098_ = _res.v1;
}
if (v___y_2098_ == 0)
{
uint8_t v___x_2099_; 
lean_dec(v___y_2097_);
v___x_2099_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2099_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2100_; uint8_t v___y_2101_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2100_ = _res.v0;
v___y_2101_ = _res.v1;
}
if (v___y_2101_ == 0)
{
lean_object* v_timeout_2102_; uint8_t v_trimProofs_2103_; uint8_t v_binaryProofs_2104_; uint8_t v_acNf_2105_; uint8_t v_andFlattening_2106_; uint8_t v_embeddedConstraintSubst_2107_; uint8_t v_structures_2108_; uint8_t v_fixedInt_2109_; uint8_t v_enums_2110_; lean_object* v_maxSteps_2111_; uint8_t v_shortCircuit_2112_; uint8_t v_solverMode_2113_; uint8_t v_uf_2114_; lean_object* v_cegarRounds_2115_; uint8_t v_epr_2116_; uint8_t v_eprSymBreak_2117_; uint8_t v_eprProjections_2118_; uint8_t v_eprRepairStratification_2119_; lean_object* v___x_2121_; uint8_t v_isShared_2122_; uint8_t v_isSharedCheck_2128_; 
v_timeout_2102_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2103_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2104_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2105_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2106_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2107_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2108_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2109_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2110_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_maxSteps_2111_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2112_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2113_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2114_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2115_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2116_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2117_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2118_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2119_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2128_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2121_ = v_config_1797_;
v_isShared_2122_ = v_isSharedCheck_2128_;
goto v_resetjp_2120_;
}
else
{
lean_inc(v_cegarRounds_2115_);
lean_inc(v_maxSteps_2111_);
lean_inc(v_timeout_2102_);
lean_dec(v_config_1797_);
v___x_2121_ = lean_box(0);
v_isShared_2122_ = v_isSharedCheck_2128_;
goto v_resetjp_2120_;
}
v_resetjp_2120_:
{
lean_object* v___x_2124_; 
if (v_isShared_2122_ == 0)
{
v___x_2124_ = v___x_2121_;
goto v_reusejp_2123_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_timeout_2102_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_maxSteps_2111_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_cegarRounds_2115_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3, v_trimProofs_2103_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 1, v_binaryProofs_2104_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 2, v_acNf_2105_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 3, v_andFlattening_2106_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2107_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 5, v_structures_2108_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 6, v_fixedInt_2109_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 7, v_enums_2110_);
v___x_2124_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2123_;
}
v_reusejp_2123_:
{
uint8_t v___x_2125_; uint8_t v_tag_2126_; 
v___x_2125_ = lean_unbox(v___y_2100_);
lean_dec(v___y_2100_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 8, v___x_2125_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 9, v_shortCircuit_2112_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 10, v_solverMode_2113_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 11, v_uf_2114_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 12, v_epr_2116_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 13, v_eprSymBreak_2117_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 14, v_eprProjections_2118_);
lean_ctor_set_uint8(v___x_2124_, sizeof(void*)*3 + 15, v_eprRepairStratification_2119_);
v_tag_2126_ = 0;
struct lean_results_1 _res = {v___x_2124_, v_tag_2126_};
return _res;
}
}
}
else
{
uint8_t v_tag_2129_; 
lean_dec_ref(v_config_1797_);
v_tag_2129_ = 1;
struct lean_results_1 _res = {v___y_2100_, v_tag_2129_};
return _res;
}
}
}
else
{
uint8_t v_tag_2130_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2130_ = 1;
struct lean_results_1 _res = {v___y_2097_, v_tag_2130_};
return _res;
}
}
}
else
{
lean_object* v___x_2131_; lean_object* v___y_2132_; uint8_t v___y_2133_; 
lean_dec_ref(v___x_1815_);
v___x_2131_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2131_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2132_ = _res.v0;
v___y_2133_ = _res.v1;
}
if (v___y_2133_ == 0)
{
uint8_t v___x_2134_; 
lean_dec(v___y_2132_);
v___x_2134_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2134_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2135_; uint8_t v___y_2136_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2135_ = _res.v0;
v___y_2136_ = _res.v1;
}
if (v___y_2136_ == 0)
{
lean_object* v_timeout_2137_; uint8_t v_trimProofs_2138_; uint8_t v_binaryProofs_2139_; uint8_t v_acNf_2140_; uint8_t v_andFlattening_2141_; uint8_t v_embeddedConstraintSubst_2142_; uint8_t v_structures_2143_; uint8_t v_enums_2144_; uint8_t v_graphviz_2145_; lean_object* v_maxSteps_2146_; uint8_t v_shortCircuit_2147_; uint8_t v_solverMode_2148_; uint8_t v_uf_2149_; lean_object* v_cegarRounds_2150_; uint8_t v_epr_2151_; uint8_t v_eprSymBreak_2152_; uint8_t v_eprProjections_2153_; uint8_t v_eprRepairStratification_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2163_; 
v_timeout_2137_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2138_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2139_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2140_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2141_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2142_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2143_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_enums_2144_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2145_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2146_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2147_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2148_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2149_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2150_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2151_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2152_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2153_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2154_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2163_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2163_ == 0)
{
v___x_2156_ = v_config_1797_;
v_isShared_2157_ = v_isSharedCheck_2163_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_cegarRounds_2150_);
lean_inc(v_maxSteps_2146_);
lean_inc(v_timeout_2137_);
lean_dec(v_config_1797_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2163_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
lean_object* v___x_2159_; 
if (v_isShared_2157_ == 0)
{
v___x_2159_ = v___x_2156_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2162_; 
v_reuseFailAlloc_2162_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2162_, 0, v_timeout_2137_);
lean_ctor_set(v_reuseFailAlloc_2162_, 1, v_maxSteps_2146_);
lean_ctor_set(v_reuseFailAlloc_2162_, 2, v_cegarRounds_2150_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3, v_trimProofs_2138_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3 + 1, v_binaryProofs_2139_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3 + 2, v_acNf_2140_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3 + 3, v_andFlattening_2141_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2142_);
lean_ctor_set_uint8(v_reuseFailAlloc_2162_, sizeof(void*)*3 + 5, v_structures_2143_);
v___x_2159_ = v_reuseFailAlloc_2162_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
uint8_t v___x_2160_; uint8_t v_tag_2161_; 
v___x_2160_ = lean_unbox(v___y_2135_);
lean_dec(v___y_2135_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 6, v___x_2160_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 7, v_enums_2144_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 8, v_graphviz_2145_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 9, v_shortCircuit_2147_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 10, v_solverMode_2148_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 11, v_uf_2149_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 12, v_epr_2151_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 13, v_eprSymBreak_2152_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 14, v_eprProjections_2153_);
lean_ctor_set_uint8(v___x_2159_, sizeof(void*)*3 + 15, v_eprRepairStratification_2154_);
v_tag_2161_ = 0;
struct lean_results_1 _res = {v___x_2159_, v_tag_2161_};
return _res;
}
}
}
else
{
uint8_t v_tag_2164_; 
lean_dec_ref(v_config_1797_);
v_tag_2164_ = 1;
struct lean_results_1 _res = {v___y_2135_, v_tag_2164_};
return _res;
}
}
}
else
{
uint8_t v_tag_2165_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2165_ = 1;
struct lean_results_1 _res = {v___y_2132_, v_tag_2165_};
return _res;
}
}
}
else
{
lean_object* v___x_2166_; lean_object* v___y_2167_; uint8_t v___y_2168_; 
lean_dec_ref(v___x_1815_);
v___x_2166_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2166_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2167_ = _res.v0;
v___y_2168_ = _res.v1;
}
if (v___y_2168_ == 0)
{
uint8_t v___x_2169_; 
lean_dec(v___y_2167_);
v___x_2169_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2169_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2170_; uint8_t v___y_2171_; 
lean_dec_ref(v___x_1816_);
lean_inc_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
lean_object* v_value_2172_; lean_object* v___y_2173_; uint8_t v___y_2174_; 
lean_dec(v___y_2170_);
v_value_2172_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_2172_);
lean_dec_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2(v_value_2172_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2173_ = _res.v0;
v___y_2174_ = _res.v1;
}
if (v___y_2174_ == 0)
{
lean_object* v_timeout_2175_; uint8_t v_trimProofs_2176_; uint8_t v_binaryProofs_2177_; uint8_t v_acNf_2178_; uint8_t v_andFlattening_2179_; uint8_t v_embeddedConstraintSubst_2180_; uint8_t v_structures_2181_; uint8_t v_fixedInt_2182_; uint8_t v_enums_2183_; uint8_t v_graphviz_2184_; lean_object* v_maxSteps_2185_; uint8_t v_shortCircuit_2186_; uint8_t v_solverMode_2187_; uint8_t v_uf_2188_; lean_object* v_cegarRounds_2189_; uint8_t v_epr_2190_; uint8_t v_eprProjections_2191_; uint8_t v_eprRepairStratification_2192_; lean_object* v___x_2194_; uint8_t v_isShared_2195_; uint8_t v_isSharedCheck_2201_; 
v_timeout_2175_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2176_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2177_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2178_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2179_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2180_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2181_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2182_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2183_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2184_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2185_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2186_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2187_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2188_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2189_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2190_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprProjections_2191_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2192_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2201_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2201_ == 0)
{
v___x_2194_ = v_config_1797_;
v_isShared_2195_ = v_isSharedCheck_2201_;
goto v_resetjp_2193_;
}
else
{
lean_inc(v_cegarRounds_2189_);
lean_inc(v_maxSteps_2185_);
lean_inc(v_timeout_2175_);
lean_dec(v_config_1797_);
v___x_2194_ = lean_box(0);
v_isShared_2195_ = v_isSharedCheck_2201_;
goto v_resetjp_2193_;
}
v_resetjp_2193_:
{
lean_object* v___x_2197_; 
if (v_isShared_2195_ == 0)
{
v___x_2197_ = v___x_2194_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2200_; 
v_reuseFailAlloc_2200_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2200_, 0, v_timeout_2175_);
lean_ctor_set(v_reuseFailAlloc_2200_, 1, v_maxSteps_2185_);
lean_ctor_set(v_reuseFailAlloc_2200_, 2, v_cegarRounds_2189_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3, v_trimProofs_2176_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 1, v_binaryProofs_2177_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 2, v_acNf_2178_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 3, v_andFlattening_2179_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2180_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 5, v_structures_2181_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 6, v_fixedInt_2182_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 7, v_enums_2183_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 8, v_graphviz_2184_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 9, v_shortCircuit_2186_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 10, v_solverMode_2187_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 11, v_uf_2188_);
lean_ctor_set_uint8(v_reuseFailAlloc_2200_, sizeof(void*)*3 + 12, v_epr_2190_);
v___x_2197_ = v_reuseFailAlloc_2200_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
uint8_t v___x_2198_; uint8_t v_tag_2199_; 
v___x_2198_ = lean_unbox(v___y_2173_);
lean_dec(v___y_2173_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*3 + 13, v___x_2198_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*3 + 14, v_eprProjections_2191_);
lean_ctor_set_uint8(v___x_2197_, sizeof(void*)*3 + 15, v_eprRepairStratification_2192_);
v_tag_2199_ = 0;
struct lean_results_1 _res = {v___x_2197_, v_tag_2199_};
return _res;
}
}
}
else
{
uint8_t v_tag_2202_; 
lean_dec_ref(v_config_1797_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2173_, v_tag_2202_};
return _res;
}
}
else
{
uint8_t v_tag_2203_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2203_ = 1;
struct lean_results_1 _res = {v___y_2170_, v_tag_2203_};
return _res;
}
}
}
else
{
uint8_t v_tag_2204_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2204_ = 1;
struct lean_results_1 _res = {v___y_2167_, v_tag_2204_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2205_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20));
v___x_2206_ = lean_string_dec_lt(v___x_1815_, v___x_2205_);
if (v___x_2206_ == 0)
{
uint8_t v___x_2207_; 
v___x_2207_ = lean_string_dec_eq(v___x_1815_, v___x_2205_);
if (v___x_2207_ == 0)
{
lean_object* v___x_2208_; uint8_t v___x_2209_; 
v___x_2208_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21));
v___x_2209_ = lean_string_dec_eq(v___x_1815_, v___x_2208_);
if (v___x_2209_ == 0)
{
lean_object* v___x_2210_; uint8_t v___x_2211_; 
v___x_2210_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_));
v___x_2211_ = lean_string_dec_eq(v___x_1815_, v___x_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; uint8_t v___x_2213_; 
v___x_2212_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22));
v___x_2213_ = lean_string_dec_eq(v___x_1815_, v___x_2212_);
if (v___x_2213_ == 0)
{
lean_object* v___x_2214_; uint8_t v___x_2215_; 
v___x_2214_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23));
v___x_2215_ = lean_string_dec_eq(v___x_1815_, v___x_2214_);
lean_dec_ref(v___x_1815_);
if (v___x_2215_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___x_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2216_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2216_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
uint8_t v___x_2219_; 
lean_dec(v___y_2217_);
v___x_2219_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2219_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2220_; uint8_t v___y_2221_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
lean_object* v_timeout_2222_; uint8_t v_trimProofs_2223_; uint8_t v_binaryProofs_2224_; uint8_t v_acNf_2225_; uint8_t v_andFlattening_2226_; uint8_t v_embeddedConstraintSubst_2227_; uint8_t v_structures_2228_; uint8_t v_fixedInt_2229_; uint8_t v_enums_2230_; uint8_t v_graphviz_2231_; lean_object* v_maxSteps_2232_; uint8_t v_shortCircuit_2233_; uint8_t v_solverMode_2234_; uint8_t v_uf_2235_; lean_object* v_cegarRounds_2236_; uint8_t v_epr_2237_; uint8_t v_eprSymBreak_2238_; uint8_t v_eprProjections_2239_; lean_object* v___x_2241_; uint8_t v_isShared_2242_; uint8_t v_isSharedCheck_2248_; 
v_timeout_2222_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2223_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2224_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2225_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2226_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2227_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2228_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2229_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2230_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2231_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2232_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2233_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2234_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2235_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2236_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2237_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2238_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2239_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_isSharedCheck_2248_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2248_ == 0)
{
v___x_2241_ = v_config_1797_;
v_isShared_2242_ = v_isSharedCheck_2248_;
goto v_resetjp_2240_;
}
else
{
lean_inc(v_cegarRounds_2236_);
lean_inc(v_maxSteps_2232_);
lean_inc(v_timeout_2222_);
lean_dec(v_config_1797_);
v___x_2241_ = lean_box(0);
v_isShared_2242_ = v_isSharedCheck_2248_;
goto v_resetjp_2240_;
}
v_resetjp_2240_:
{
lean_object* v___x_2244_; 
if (v_isShared_2242_ == 0)
{
v___x_2244_ = v___x_2241_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2247_; 
v_reuseFailAlloc_2247_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2247_, 0, v_timeout_2222_);
lean_ctor_set(v_reuseFailAlloc_2247_, 1, v_maxSteps_2232_);
lean_ctor_set(v_reuseFailAlloc_2247_, 2, v_cegarRounds_2236_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3, v_trimProofs_2223_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 1, v_binaryProofs_2224_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 2, v_acNf_2225_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 3, v_andFlattening_2226_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2227_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 5, v_structures_2228_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 6, v_fixedInt_2229_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 7, v_enums_2230_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 8, v_graphviz_2231_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 9, v_shortCircuit_2233_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 10, v_solverMode_2234_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 11, v_uf_2235_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 12, v_epr_2237_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 13, v_eprSymBreak_2238_);
lean_ctor_set_uint8(v_reuseFailAlloc_2247_, sizeof(void*)*3 + 14, v_eprProjections_2239_);
v___x_2244_ = v_reuseFailAlloc_2247_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
uint8_t v___x_2245_; uint8_t v_tag_2246_; 
v___x_2245_ = lean_unbox(v___y_2220_);
lean_dec(v___y_2220_);
lean_ctor_set_uint8(v___x_2244_, sizeof(void*)*3 + 15, v___x_2245_);
v_tag_2246_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2246_};
return _res;
}
}
}
else
{
uint8_t v_tag_2249_; 
lean_dec_ref(v_config_1797_);
v_tag_2249_ = 1;
struct lean_results_1 _res = {v___y_2220_, v_tag_2249_};
return _res;
}
}
}
else
{
uint8_t v_tag_2250_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2250_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2250_};
return _res;
}
}
}
else
{
lean_object* v___x_2251_; lean_object* v___y_2252_; uint8_t v___y_2253_; 
lean_dec_ref(v___x_1815_);
v___x_2251_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2251_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2252_ = _res.v0;
v___y_2253_ = _res.v1;
}
if (v___y_2253_ == 0)
{
uint8_t v___x_2254_; 
lean_dec(v___y_2252_);
v___x_2254_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2254_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2255_; uint8_t v___y_2256_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2255_ = _res.v0;
v___y_2256_ = _res.v1;
}
if (v___y_2256_ == 0)
{
lean_object* v_timeout_2257_; uint8_t v_trimProofs_2258_; uint8_t v_binaryProofs_2259_; uint8_t v_acNf_2260_; uint8_t v_andFlattening_2261_; uint8_t v_embeddedConstraintSubst_2262_; uint8_t v_structures_2263_; uint8_t v_fixedInt_2264_; uint8_t v_enums_2265_; uint8_t v_graphviz_2266_; lean_object* v_maxSteps_2267_; uint8_t v_shortCircuit_2268_; uint8_t v_solverMode_2269_; uint8_t v_uf_2270_; lean_object* v_cegarRounds_2271_; uint8_t v_epr_2272_; uint8_t v_eprSymBreak_2273_; uint8_t v_eprRepairStratification_2274_; lean_object* v___x_2276_; uint8_t v_isShared_2277_; uint8_t v_isSharedCheck_2283_; 
v_timeout_2257_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2258_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2259_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2260_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2261_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2262_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2263_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2264_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2265_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2266_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2267_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2268_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2269_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2270_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2271_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2272_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2273_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprRepairStratification_2274_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2283_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2283_ == 0)
{
v___x_2276_ = v_config_1797_;
v_isShared_2277_ = v_isSharedCheck_2283_;
goto v_resetjp_2275_;
}
else
{
lean_inc(v_cegarRounds_2271_);
lean_inc(v_maxSteps_2267_);
lean_inc(v_timeout_2257_);
lean_dec(v_config_1797_);
v___x_2276_ = lean_box(0);
v_isShared_2277_ = v_isSharedCheck_2283_;
goto v_resetjp_2275_;
}
v_resetjp_2275_:
{
lean_object* v___x_2279_; 
if (v_isShared_2277_ == 0)
{
v___x_2279_ = v___x_2276_;
goto v_reusejp_2278_;
}
else
{
lean_object* v_reuseFailAlloc_2282_; 
v_reuseFailAlloc_2282_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2282_, 0, v_timeout_2257_);
lean_ctor_set(v_reuseFailAlloc_2282_, 1, v_maxSteps_2267_);
lean_ctor_set(v_reuseFailAlloc_2282_, 2, v_cegarRounds_2271_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3, v_trimProofs_2258_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 1, v_binaryProofs_2259_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 2, v_acNf_2260_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 3, v_andFlattening_2261_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2262_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 5, v_structures_2263_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 6, v_fixedInt_2264_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 7, v_enums_2265_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 8, v_graphviz_2266_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 9, v_shortCircuit_2268_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 10, v_solverMode_2269_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 11, v_uf_2270_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 12, v_epr_2272_);
lean_ctor_set_uint8(v_reuseFailAlloc_2282_, sizeof(void*)*3 + 13, v_eprSymBreak_2273_);
v___x_2279_ = v_reuseFailAlloc_2282_;
goto v_reusejp_2278_;
}
v_reusejp_2278_:
{
uint8_t v___x_2280_; uint8_t v_tag_2281_; 
v___x_2280_ = lean_unbox(v___y_2255_);
lean_dec(v___y_2255_);
lean_ctor_set_uint8(v___x_2279_, sizeof(void*)*3 + 14, v___x_2280_);
lean_ctor_set_uint8(v___x_2279_, sizeof(void*)*3 + 15, v_eprRepairStratification_2274_);
v_tag_2281_ = 0;
struct lean_results_1 _res = {v___x_2279_, v_tag_2281_};
return _res;
}
}
}
else
{
uint8_t v_tag_2284_; 
lean_dec_ref(v_config_1797_);
v_tag_2284_ = 1;
struct lean_results_1 _res = {v___y_2255_, v_tag_2284_};
return _res;
}
}
}
else
{
uint8_t v_tag_2285_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2285_ = 1;
struct lean_results_1 _res = {v___y_2252_, v_tag_2285_};
return _res;
}
}
}
else
{
lean_object* v___x_2286_; lean_object* v___y_2287_; uint8_t v___y_2288_; 
lean_dec_ref(v___x_1815_);
v___x_2286_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2286_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
if (v___y_2288_ == 0)
{
uint8_t v___x_2289_; 
lean_dec(v___y_2287_);
v___x_2289_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2289_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2290_; uint8_t v___y_2291_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2290_ = _res.v0;
v___y_2291_ = _res.v1;
}
if (v___y_2291_ == 0)
{
lean_object* v_timeout_2292_; uint8_t v_trimProofs_2293_; uint8_t v_binaryProofs_2294_; uint8_t v_acNf_2295_; uint8_t v_andFlattening_2296_; uint8_t v_embeddedConstraintSubst_2297_; uint8_t v_structures_2298_; uint8_t v_fixedInt_2299_; uint8_t v_enums_2300_; uint8_t v_graphviz_2301_; lean_object* v_maxSteps_2302_; uint8_t v_shortCircuit_2303_; uint8_t v_solverMode_2304_; uint8_t v_uf_2305_; lean_object* v_cegarRounds_2306_; uint8_t v_eprSymBreak_2307_; uint8_t v_eprProjections_2308_; uint8_t v_eprRepairStratification_2309_; lean_object* v___x_2311_; uint8_t v_isShared_2312_; uint8_t v_isSharedCheck_2318_; 
v_timeout_2292_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2293_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2294_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2295_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2296_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2297_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2298_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2299_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2300_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2301_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2302_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2303_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2304_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2305_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2306_ = lean_ctor_get(v_config_1797_, 2);
v_eprSymBreak_2307_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2308_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2309_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2318_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2311_ = v_config_1797_;
v_isShared_2312_ = v_isSharedCheck_2318_;
goto v_resetjp_2310_;
}
else
{
lean_inc(v_cegarRounds_2306_);
lean_inc(v_maxSteps_2302_);
lean_inc(v_timeout_2292_);
lean_dec(v_config_1797_);
v___x_2311_ = lean_box(0);
v_isShared_2312_ = v_isSharedCheck_2318_;
goto v_resetjp_2310_;
}
v_resetjp_2310_:
{
lean_object* v___x_2314_; 
if (v_isShared_2312_ == 0)
{
v___x_2314_ = v___x_2311_;
goto v_reusejp_2313_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_timeout_2292_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_maxSteps_2302_);
lean_ctor_set(v_reuseFailAlloc_2317_, 2, v_cegarRounds_2306_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3, v_trimProofs_2293_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 1, v_binaryProofs_2294_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 2, v_acNf_2295_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 3, v_andFlattening_2296_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2297_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 5, v_structures_2298_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 6, v_fixedInt_2299_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 7, v_enums_2300_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 8, v_graphviz_2301_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 9, v_shortCircuit_2303_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 10, v_solverMode_2304_);
lean_ctor_set_uint8(v_reuseFailAlloc_2317_, sizeof(void*)*3 + 11, v_uf_2305_);
v___x_2314_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2313_;
}
v_reusejp_2313_:
{
uint8_t v___x_2315_; uint8_t v_tag_2316_; 
v___x_2315_ = lean_unbox(v___y_2290_);
lean_dec(v___y_2290_);
lean_ctor_set_uint8(v___x_2314_, sizeof(void*)*3 + 12, v___x_2315_);
lean_ctor_set_uint8(v___x_2314_, sizeof(void*)*3 + 13, v_eprSymBreak_2307_);
lean_ctor_set_uint8(v___x_2314_, sizeof(void*)*3 + 14, v_eprProjections_2308_);
lean_ctor_set_uint8(v___x_2314_, sizeof(void*)*3 + 15, v_eprRepairStratification_2309_);
v_tag_2316_ = 0;
struct lean_results_1 _res = {v___x_2314_, v_tag_2316_};
return _res;
}
}
}
else
{
uint8_t v_tag_2319_; 
lean_dec_ref(v_config_1797_);
v_tag_2319_ = 1;
struct lean_results_1 _res = {v___y_2290_, v_tag_2319_};
return _res;
}
}
}
else
{
uint8_t v_tag_2320_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2320_ = 1;
struct lean_results_1 _res = {v___y_2287_, v_tag_2320_};
return _res;
}
}
}
else
{
lean_object* v___x_2321_; lean_object* v___y_2322_; uint8_t v___y_2323_; 
lean_dec_ref(v___x_1815_);
v___x_2321_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2321_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
if (v___y_2323_ == 0)
{
uint8_t v___x_2324_; 
lean_dec(v___y_2322_);
v___x_2324_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2324_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2325_; uint8_t v___y_2326_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2325_ = _res.v0;
v___y_2326_ = _res.v1;
}
if (v___y_2326_ == 0)
{
lean_object* v_timeout_2327_; uint8_t v_trimProofs_2328_; uint8_t v_binaryProofs_2329_; uint8_t v_acNf_2330_; uint8_t v_andFlattening_2331_; uint8_t v_embeddedConstraintSubst_2332_; uint8_t v_structures_2333_; uint8_t v_fixedInt_2334_; uint8_t v_graphviz_2335_; lean_object* v_maxSteps_2336_; uint8_t v_shortCircuit_2337_; uint8_t v_solverMode_2338_; uint8_t v_uf_2339_; lean_object* v_cegarRounds_2340_; uint8_t v_epr_2341_; uint8_t v_eprSymBreak_2342_; uint8_t v_eprProjections_2343_; uint8_t v_eprRepairStratification_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2353_; 
v_timeout_2327_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2328_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2329_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2330_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2331_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2332_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2333_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2334_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_graphviz_2335_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2336_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2337_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2338_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2339_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2340_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2341_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2342_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2343_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2344_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2353_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2353_ == 0)
{
v___x_2346_ = v_config_1797_;
v_isShared_2347_ = v_isSharedCheck_2353_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_cegarRounds_2340_);
lean_inc(v_maxSteps_2336_);
lean_inc(v_timeout_2327_);
lean_dec(v_config_1797_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2353_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2349_; 
if (v_isShared_2347_ == 0)
{
v___x_2349_ = v___x_2346_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2352_; 
v_reuseFailAlloc_2352_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2352_, 0, v_timeout_2327_);
lean_ctor_set(v_reuseFailAlloc_2352_, 1, v_maxSteps_2336_);
lean_ctor_set(v_reuseFailAlloc_2352_, 2, v_cegarRounds_2340_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3, v_trimProofs_2328_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 1, v_binaryProofs_2329_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 2, v_acNf_2330_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 3, v_andFlattening_2331_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2332_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 5, v_structures_2333_);
lean_ctor_set_uint8(v_reuseFailAlloc_2352_, sizeof(void*)*3 + 6, v_fixedInt_2334_);
v___x_2349_ = v_reuseFailAlloc_2352_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
uint8_t v___x_2350_; uint8_t v_tag_2351_; 
v___x_2350_ = lean_unbox(v___y_2325_);
lean_dec(v___y_2325_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 7, v___x_2350_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 8, v_graphviz_2335_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 9, v_shortCircuit_2337_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 10, v_solverMode_2338_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 11, v_uf_2339_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 12, v_epr_2341_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 13, v_eprSymBreak_2342_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 14, v_eprProjections_2343_);
lean_ctor_set_uint8(v___x_2349_, sizeof(void*)*3 + 15, v_eprRepairStratification_2344_);
v_tag_2351_ = 0;
struct lean_results_1 _res = {v___x_2349_, v_tag_2351_};
return _res;
}
}
}
else
{
uint8_t v_tag_2354_; 
lean_dec_ref(v_config_1797_);
v_tag_2354_ = 1;
struct lean_results_1 _res = {v___y_2325_, v_tag_2354_};
return _res;
}
}
}
else
{
uint8_t v_tag_2355_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2355_ = 1;
struct lean_results_1 _res = {v___y_2322_, v_tag_2355_};
return _res;
}
}
}
else
{
lean_object* v___x_2356_; lean_object* v___y_2357_; uint8_t v___y_2358_; 
lean_dec_ref(v___x_1815_);
v___x_2356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2356_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2357_ = _res.v0;
v___y_2358_ = _res.v1;
}
if (v___y_2358_ == 0)
{
uint8_t v___x_2359_; 
lean_dec(v___y_2357_);
v___x_2359_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2359_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2360_; uint8_t v___y_2361_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
if (v___y_2361_ == 0)
{
lean_object* v_timeout_2362_; uint8_t v_trimProofs_2363_; uint8_t v_binaryProofs_2364_; uint8_t v_acNf_2365_; uint8_t v_andFlattening_2366_; uint8_t v_structures_2367_; uint8_t v_fixedInt_2368_; uint8_t v_enums_2369_; uint8_t v_graphviz_2370_; lean_object* v_maxSteps_2371_; uint8_t v_shortCircuit_2372_; uint8_t v_solverMode_2373_; uint8_t v_uf_2374_; lean_object* v_cegarRounds_2375_; uint8_t v_epr_2376_; uint8_t v_eprSymBreak_2377_; uint8_t v_eprProjections_2378_; uint8_t v_eprRepairStratification_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2388_; 
v_timeout_2362_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2363_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2364_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2365_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2366_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_structures_2367_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2368_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2369_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2370_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2371_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2372_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2373_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2374_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2375_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2376_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2377_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2378_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2379_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2388_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2381_ = v_config_1797_;
v_isShared_2382_ = v_isSharedCheck_2388_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_cegarRounds_2375_);
lean_inc(v_maxSteps_2371_);
lean_inc(v_timeout_2362_);
lean_dec(v_config_1797_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2388_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v___x_2384_; 
if (v_isShared_2382_ == 0)
{
v___x_2384_ = v___x_2381_;
goto v_reusejp_2383_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_timeout_2362_);
lean_ctor_set(v_reuseFailAlloc_2387_, 1, v_maxSteps_2371_);
lean_ctor_set(v_reuseFailAlloc_2387_, 2, v_cegarRounds_2375_);
lean_ctor_set_uint8(v_reuseFailAlloc_2387_, sizeof(void*)*3, v_trimProofs_2363_);
lean_ctor_set_uint8(v_reuseFailAlloc_2387_, sizeof(void*)*3 + 1, v_binaryProofs_2364_);
lean_ctor_set_uint8(v_reuseFailAlloc_2387_, sizeof(void*)*3 + 2, v_acNf_2365_);
lean_ctor_set_uint8(v_reuseFailAlloc_2387_, sizeof(void*)*3 + 3, v_andFlattening_2366_);
v___x_2384_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2383_;
}
v_reusejp_2383_:
{
uint8_t v___x_2385_; uint8_t v_tag_2386_; 
v___x_2385_ = lean_unbox(v___y_2360_);
lean_dec(v___y_2360_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 4, v___x_2385_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 5, v_structures_2367_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 6, v_fixedInt_2368_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 7, v_enums_2369_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 8, v_graphviz_2370_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 9, v_shortCircuit_2372_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 10, v_solverMode_2373_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 11, v_uf_2374_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 12, v_epr_2376_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 13, v_eprSymBreak_2377_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 14, v_eprProjections_2378_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 15, v_eprRepairStratification_2379_);
v_tag_2386_ = 0;
struct lean_results_1 _res = {v___x_2384_, v_tag_2386_};
return _res;
}
}
}
else
{
uint8_t v_tag_2389_; 
lean_dec_ref(v_config_1797_);
v_tag_2389_ = 1;
struct lean_results_1 _res = {v___y_2360_, v_tag_2389_};
return _res;
}
}
}
else
{
uint8_t v_tag_2390_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2390_ = 1;
struct lean_results_1 _res = {v___y_2357_, v_tag_2390_};
return _res;
}
}
}
else
{
lean_object* v___x_2391_; uint8_t v___x_2392_; 
v___x_2391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29));
v___x_2392_ = lean_string_dec_eq(v___x_1815_, v___x_2391_);
if (v___x_2392_ == 0)
{
lean_object* v___x_2393_; uint8_t v___x_2394_; 
v___x_2393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30));
v___x_2394_ = lean_string_dec_eq(v___x_1815_, v___x_2393_);
if (v___x_2394_ == 0)
{
lean_object* v___x_2395_; uint8_t v___x_2396_; 
v___x_2395_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31));
v___x_2396_ = lean_string_dec_eq(v___x_1815_, v___x_2395_);
if (v___x_2396_ == 0)
{
lean_object* v___x_2397_; uint8_t v___x_2398_; 
v___x_2397_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32));
v___x_2398_ = lean_string_dec_eq(v___x_1815_, v___x_2397_);
if (v___x_2398_ == 0)
{
lean_object* v___x_2399_; uint8_t v___x_2400_; 
lean_dec_ref(v_config_1797_);
v___x_2399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__33));
v___x_2400_ = lean_string_dec_eq(v___x_1815_, v___x_2399_);
lean_dec_ref(v___x_1815_);
if (v___x_2400_ == 0)
{
lean_dec_ref(v_item_1798_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
uint8_t v___x_2401_; 
v___x_2401_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2401_ == 0)
{
lean_dec_ref(v_item_1798_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v_value_2402_; 
lean_dec_ref(v___x_1816_);
v_value_2402_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_2402_);
lean_dec_ref(v_item_1798_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3(v_value_2402_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
}
}
}
else
{
lean_object* v___x_2405_; lean_object* v___y_2406_; uint8_t v___y_2407_; 
lean_dec_ref(v___x_1815_);
v___x_2405_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2405_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
uint8_t v___x_2408_; 
lean_dec(v___y_2406_);
v___x_2408_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2408_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2409_; uint8_t v___y_2410_; 
lean_dec_ref(v___x_1816_);
lean_inc_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
lean_object* v_value_2411_; lean_object* v___y_2412_; uint8_t v___y_2413_; 
lean_dec(v___y_2409_);
v_value_2411_ = lean_ctor_get(v_item_1798_, 2);
lean_inc(v_value_2411_);
lean_dec_ref(v_item_1798_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_2411_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2412_ = _res.v0;
v___y_2413_ = _res.v1;
}
if (v___y_2413_ == 0)
{
lean_object* v_timeout_2414_; uint8_t v_trimProofs_2415_; uint8_t v_binaryProofs_2416_; uint8_t v_acNf_2417_; uint8_t v_andFlattening_2418_; uint8_t v_embeddedConstraintSubst_2419_; uint8_t v_structures_2420_; uint8_t v_fixedInt_2421_; uint8_t v_enums_2422_; uint8_t v_graphviz_2423_; lean_object* v_maxSteps_2424_; uint8_t v_shortCircuit_2425_; uint8_t v_solverMode_2426_; uint8_t v_uf_2427_; uint8_t v_epr_2428_; uint8_t v_eprSymBreak_2429_; uint8_t v_eprProjections_2430_; uint8_t v_eprRepairStratification_2431_; lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2439_; 
v_timeout_2414_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2415_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2416_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2417_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2418_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2419_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2420_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2421_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2422_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2423_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2424_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2425_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2426_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2427_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_epr_2428_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2429_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2430_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2431_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2439_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2439_ == 0)
{
lean_object* v_unused_2440_; 
v_unused_2440_ = lean_ctor_get(v_config_1797_, 2);
lean_dec(v_unused_2440_);
v___x_2433_ = v_config_1797_;
v_isShared_2434_ = v_isSharedCheck_2439_;
goto v_resetjp_2432_;
}
else
{
lean_inc(v_maxSteps_2424_);
lean_inc(v_timeout_2414_);
lean_dec(v_config_1797_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2439_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v___x_2436_; 
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 2, v___y_2412_);
v___x_2436_ = v___x_2433_;
goto v_reusejp_2435_;
}
else
{
lean_object* v_reuseFailAlloc_2438_; 
v_reuseFailAlloc_2438_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2438_, 0, v_timeout_2414_);
lean_ctor_set(v_reuseFailAlloc_2438_, 1, v_maxSteps_2424_);
lean_ctor_set(v_reuseFailAlloc_2438_, 2, v___y_2412_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3, v_trimProofs_2415_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 1, v_binaryProofs_2416_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 2, v_acNf_2417_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 3, v_andFlattening_2418_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2419_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 5, v_structures_2420_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 6, v_fixedInt_2421_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 7, v_enums_2422_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 8, v_graphviz_2423_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 9, v_shortCircuit_2425_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 10, v_solverMode_2426_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 11, v_uf_2427_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 12, v_epr_2428_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 13, v_eprSymBreak_2429_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 14, v_eprProjections_2430_);
lean_ctor_set_uint8(v_reuseFailAlloc_2438_, sizeof(void*)*3 + 15, v_eprRepairStratification_2431_);
v___x_2436_ = v_reuseFailAlloc_2438_;
goto v_reusejp_2435_;
}
v_reusejp_2435_:
{
uint8_t v_tag_2437_; 
v_tag_2437_ = 0;
struct lean_results_1 _res = {v___x_2436_, v_tag_2437_};
return _res;
}
}
}
else
{
uint8_t v_tag_2441_; 
lean_dec_ref(v_config_1797_);
v_tag_2441_ = 1;
struct lean_results_1 _res = {v___y_2412_, v_tag_2441_};
return _res;
}
}
else
{
uint8_t v_tag_2442_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2442_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2442_};
return _res;
}
}
}
else
{
uint8_t v_tag_2443_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2443_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2443_};
return _res;
}
}
}
else
{
lean_object* v___x_2444_; lean_object* v___y_2445_; uint8_t v___y_2446_; 
lean_dec_ref(v___x_1815_);
v___x_2444_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2444_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2445_ = _res.v0;
v___y_2446_ = _res.v1;
}
if (v___y_2446_ == 0)
{
uint8_t v___x_2447_; 
lean_dec(v___y_2445_);
v___x_2447_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2447_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2448_; uint8_t v___y_2449_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2448_ = _res.v0;
v___y_2449_ = _res.v1;
}
if (v___y_2449_ == 0)
{
lean_object* v_timeout_2450_; uint8_t v_trimProofs_2451_; uint8_t v_acNf_2452_; uint8_t v_andFlattening_2453_; uint8_t v_embeddedConstraintSubst_2454_; uint8_t v_structures_2455_; uint8_t v_fixedInt_2456_; uint8_t v_enums_2457_; uint8_t v_graphviz_2458_; lean_object* v_maxSteps_2459_; uint8_t v_shortCircuit_2460_; uint8_t v_solverMode_2461_; uint8_t v_uf_2462_; lean_object* v_cegarRounds_2463_; uint8_t v_epr_2464_; uint8_t v_eprSymBreak_2465_; uint8_t v_eprProjections_2466_; uint8_t v_eprRepairStratification_2467_; lean_object* v___x_2469_; uint8_t v_isShared_2470_; uint8_t v_isSharedCheck_2476_; 
v_timeout_2450_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2451_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_acNf_2452_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_andFlattening_2453_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2454_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2455_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2456_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2457_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2458_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2459_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2460_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2461_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2462_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2463_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2464_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2465_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2466_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2467_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2476_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2476_ == 0)
{
v___x_2469_ = v_config_1797_;
v_isShared_2470_ = v_isSharedCheck_2476_;
goto v_resetjp_2468_;
}
else
{
lean_inc(v_cegarRounds_2463_);
lean_inc(v_maxSteps_2459_);
lean_inc(v_timeout_2450_);
lean_dec(v_config_1797_);
v___x_2469_ = lean_box(0);
v_isShared_2470_ = v_isSharedCheck_2476_;
goto v_resetjp_2468_;
}
v_resetjp_2468_:
{
lean_object* v___x_2472_; 
if (v_isShared_2470_ == 0)
{
v___x_2472_ = v___x_2469_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2475_; 
v_reuseFailAlloc_2475_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2475_, 0, v_timeout_2450_);
lean_ctor_set(v_reuseFailAlloc_2475_, 1, v_maxSteps_2459_);
lean_ctor_set(v_reuseFailAlloc_2475_, 2, v_cegarRounds_2463_);
lean_ctor_set_uint8(v_reuseFailAlloc_2475_, sizeof(void*)*3, v_trimProofs_2451_);
v___x_2472_ = v_reuseFailAlloc_2475_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
uint8_t v___x_2473_; uint8_t v_tag_2474_; 
v___x_2473_ = lean_unbox(v___y_2448_);
lean_dec(v___y_2448_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 1, v___x_2473_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 2, v_acNf_2452_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 3, v_andFlattening_2453_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2454_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 5, v_structures_2455_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 6, v_fixedInt_2456_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 7, v_enums_2457_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 8, v_graphviz_2458_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 9, v_shortCircuit_2460_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 10, v_solverMode_2461_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 11, v_uf_2462_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 12, v_epr_2464_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 13, v_eprSymBreak_2465_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 14, v_eprProjections_2466_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*3 + 15, v_eprRepairStratification_2467_);
v_tag_2474_ = 0;
struct lean_results_1 _res = {v___x_2472_, v_tag_2474_};
return _res;
}
}
}
else
{
uint8_t v_tag_2477_; 
lean_dec_ref(v_config_1797_);
v_tag_2477_ = 1;
struct lean_results_1 _res = {v___y_2448_, v_tag_2477_};
return _res;
}
}
}
else
{
uint8_t v_tag_2478_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2478_ = 1;
struct lean_results_1 _res = {v___y_2445_, v_tag_2478_};
return _res;
}
}
}
else
{
lean_object* v___x_2479_; lean_object* v___y_2480_; uint8_t v___y_2481_; 
lean_dec_ref(v___x_1815_);
v___x_2479_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2479_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2480_ = _res.v0;
v___y_2481_ = _res.v1;
}
if (v___y_2481_ == 0)
{
uint8_t v___x_2482_; 
lean_dec(v___y_2480_);
v___x_2482_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2482_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2483_; uint8_t v___y_2484_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2483_ = _res.v0;
v___y_2484_ = _res.v1;
}
if (v___y_2484_ == 0)
{
lean_object* v_timeout_2485_; uint8_t v_trimProofs_2486_; uint8_t v_binaryProofs_2487_; uint8_t v_acNf_2488_; uint8_t v_embeddedConstraintSubst_2489_; uint8_t v_structures_2490_; uint8_t v_fixedInt_2491_; uint8_t v_enums_2492_; uint8_t v_graphviz_2493_; lean_object* v_maxSteps_2494_; uint8_t v_shortCircuit_2495_; uint8_t v_solverMode_2496_; uint8_t v_uf_2497_; lean_object* v_cegarRounds_2498_; uint8_t v_epr_2499_; uint8_t v_eprSymBreak_2500_; uint8_t v_eprProjections_2501_; uint8_t v_eprRepairStratification_2502_; lean_object* v___x_2504_; uint8_t v_isShared_2505_; uint8_t v_isSharedCheck_2511_; 
v_timeout_2485_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2486_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2487_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_acNf_2488_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 2);
v_embeddedConstraintSubst_2489_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2490_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2491_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2492_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2493_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2494_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2495_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2496_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2497_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2498_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2499_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2500_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2501_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2502_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2504_ = v_config_1797_;
v_isShared_2505_ = v_isSharedCheck_2511_;
goto v_resetjp_2503_;
}
else
{
lean_inc(v_cegarRounds_2498_);
lean_inc(v_maxSteps_2494_);
lean_inc(v_timeout_2485_);
lean_dec(v_config_1797_);
v___x_2504_ = lean_box(0);
v_isShared_2505_ = v_isSharedCheck_2511_;
goto v_resetjp_2503_;
}
v_resetjp_2503_:
{
lean_object* v___x_2507_; 
if (v_isShared_2505_ == 0)
{
v___x_2507_ = v___x_2504_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2510_; 
v_reuseFailAlloc_2510_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2510_, 0, v_timeout_2485_);
lean_ctor_set(v_reuseFailAlloc_2510_, 1, v_maxSteps_2494_);
lean_ctor_set(v_reuseFailAlloc_2510_, 2, v_cegarRounds_2498_);
lean_ctor_set_uint8(v_reuseFailAlloc_2510_, sizeof(void*)*3, v_trimProofs_2486_);
lean_ctor_set_uint8(v_reuseFailAlloc_2510_, sizeof(void*)*3 + 1, v_binaryProofs_2487_);
lean_ctor_set_uint8(v_reuseFailAlloc_2510_, sizeof(void*)*3 + 2, v_acNf_2488_);
v___x_2507_ = v_reuseFailAlloc_2510_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
uint8_t v___x_2508_; uint8_t v_tag_2509_; 
v___x_2508_ = lean_unbox(v___y_2483_);
lean_dec(v___y_2483_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 3, v___x_2508_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2489_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 5, v_structures_2490_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 6, v_fixedInt_2491_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 7, v_enums_2492_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 8, v_graphviz_2493_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 9, v_shortCircuit_2495_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 10, v_solverMode_2496_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 11, v_uf_2497_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 12, v_epr_2499_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 13, v_eprSymBreak_2500_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 14, v_eprProjections_2501_);
lean_ctor_set_uint8(v___x_2507_, sizeof(void*)*3 + 15, v_eprRepairStratification_2502_);
v_tag_2509_ = 0;
struct lean_results_1 _res = {v___x_2507_, v_tag_2509_};
return _res;
}
}
}
else
{
uint8_t v_tag_2512_; 
lean_dec_ref(v_config_1797_);
v_tag_2512_ = 1;
struct lean_results_1 _res = {v___y_2483_, v_tag_2512_};
return _res;
}
}
}
else
{
uint8_t v_tag_2513_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2513_ = 1;
struct lean_results_1 _res = {v___y_2480_, v_tag_2513_};
return _res;
}
}
}
else
{
lean_object* v___x_2514_; lean_object* v___y_2515_; uint8_t v___y_2516_; 
lean_dec_ref(v___x_1815_);
v___x_2514_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_1798_, v___x_2514_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2515_ = _res.v0;
v___y_2516_ = _res.v1;
}
if (v___y_2516_ == 0)
{
uint8_t v___x_2517_; 
lean_dec(v___y_2515_);
v___x_2517_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_1816_);
if (v___x_2517_ == 0)
{
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_item_1807_ = v___x_1816_;
goto v___jp_1806_;
}
else
{
lean_object* v___y_2518_; uint8_t v___y_2519_; 
lean_dec_ref(v___x_1816_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_1798_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
if (v___y_2519_ == 0)
{
lean_object* v_timeout_2520_; uint8_t v_trimProofs_2521_; uint8_t v_binaryProofs_2522_; uint8_t v_andFlattening_2523_; uint8_t v_embeddedConstraintSubst_2524_; uint8_t v_structures_2525_; uint8_t v_fixedInt_2526_; uint8_t v_enums_2527_; uint8_t v_graphviz_2528_; lean_object* v_maxSteps_2529_; uint8_t v_shortCircuit_2530_; uint8_t v_solverMode_2531_; uint8_t v_uf_2532_; lean_object* v_cegarRounds_2533_; uint8_t v_epr_2534_; uint8_t v_eprSymBreak_2535_; uint8_t v_eprProjections_2536_; uint8_t v_eprRepairStratification_2537_; lean_object* v___x_2539_; uint8_t v_isShared_2540_; uint8_t v_isSharedCheck_2546_; 
v_timeout_2520_ = lean_ctor_get(v_config_1797_, 0);
v_trimProofs_2521_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3);
v_binaryProofs_2522_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 1);
v_andFlattening_2523_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2524_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 4);
v_structures_2525_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 5);
v_fixedInt_2526_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 6);
v_enums_2527_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 7);
v_graphviz_2528_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 8);
v_maxSteps_2529_ = lean_ctor_get(v_config_1797_, 1);
v_shortCircuit_2530_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 9);
v_solverMode_2531_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 10);
v_uf_2532_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 11);
v_cegarRounds_2533_ = lean_ctor_get(v_config_1797_, 2);
v_epr_2534_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 12);
v_eprSymBreak_2535_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 13);
v_eprProjections_2536_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2537_ = lean_ctor_get_uint8(v_config_1797_, sizeof(void*)*3 + 15);
v_isSharedCheck_2546_ = !lean_is_exclusive(v_config_1797_);
if (v_isSharedCheck_2546_ == 0)
{
v___x_2539_ = v_config_1797_;
v_isShared_2540_ = v_isSharedCheck_2546_;
goto v_resetjp_2538_;
}
else
{
lean_inc(v_cegarRounds_2533_);
lean_inc(v_maxSteps_2529_);
lean_inc(v_timeout_2520_);
lean_dec(v_config_1797_);
v___x_2539_ = lean_box(0);
v_isShared_2540_ = v_isSharedCheck_2546_;
goto v_resetjp_2538_;
}
v_resetjp_2538_:
{
lean_object* v___x_2542_; 
if (v_isShared_2540_ == 0)
{
v___x_2542_ = v___x_2539_;
goto v_reusejp_2541_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v_timeout_2520_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_maxSteps_2529_);
lean_ctor_set(v_reuseFailAlloc_2545_, 2, v_cegarRounds_2533_);
lean_ctor_set_uint8(v_reuseFailAlloc_2545_, sizeof(void*)*3, v_trimProofs_2521_);
lean_ctor_set_uint8(v_reuseFailAlloc_2545_, sizeof(void*)*3 + 1, v_binaryProofs_2522_);
v___x_2542_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2541_;
}
v_reusejp_2541_:
{
uint8_t v___x_2543_; uint8_t v_tag_2544_; 
v___x_2543_ = lean_unbox(v___y_2518_);
lean_dec(v___y_2518_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 2, v___x_2543_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 3, v_andFlattening_2523_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2524_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 5, v_structures_2525_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 6, v_fixedInt_2526_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 7, v_enums_2527_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 8, v_graphviz_2528_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 9, v_shortCircuit_2530_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 10, v_solverMode_2531_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 11, v_uf_2532_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 12, v_epr_2534_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 13, v_eprSymBreak_2535_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 14, v_eprProjections_2536_);
lean_ctor_set_uint8(v___x_2542_, sizeof(void*)*3 + 15, v_eprRepairStratification_2537_);
v_tag_2544_ = 0;
struct lean_results_1 _res = {v___x_2542_, v_tag_2544_};
return _res;
}
}
}
else
{
uint8_t v_tag_2547_; 
lean_dec_ref(v_config_1797_);
v_tag_2547_ = 1;
struct lean_results_1 _res = {v___y_2518_, v_tag_2547_};
return _res;
}
}
}
else
{
uint8_t v_tag_2548_; 
lean_dec_ref(v___x_1816_);
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2548_ = 1;
struct lean_results_1 _res = {v___y_2515_, v_tag_2548_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_config_1797_);
v_item_1807_ = v_item_1798_;
goto v___jp_1806_;
}
}
else
{
uint8_t v_tag_2549_; 
lean_dec_ref(v_item_1798_);
lean_dec_ref(v_config_1797_);
v_tag_2549_ = 1;
struct lean_results_1 _res = {v___y_1812_, v_tag_2549_};
return _res;
}
v___jp_1806_:
{
lean_object* v___x_1808_; 
v___x_1808_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_1807_, v___x_1808_, v___y_1799_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_2550_, lean_object* v_item_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_){
_start:
{
lean_object* v_res_2559_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0(v_config_2550_, v_item_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_);
v_res_2559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2559_, 0, _res.v0);
}
lean_dec(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v___y_2555_);
lean_dec_ref(v___y_2554_);
lean_dec(v___y_2553_);
lean_dec_ref(v___y_2552_);
return v_res_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6(lean_object* v_e_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v_e_2562_, v___y_2566_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___boxed(lean_object* v_e_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_){
_start:
{
lean_object* v_res_2580_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6(v_e_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_, v___y_2578_);
v_res_2580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2580_, 0, _res.v0);
}
lean_dec(v___y_2578_);
lean_dec_ref(v___y_2577_);
lean_dec(v___y_2576_);
lean_dec_ref(v___y_2575_);
lean_dec(v___y_2574_);
lean_dec_ref(v___y_2573_);
return v_res_2580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8(lean_object* v_00_u03b1_2581_, lean_object* v___y_2582_, lean_object* v___y_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_){
_start:
{
return l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___boxed(lean_object* v_00_u03b1_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_, lean_object* v___y_2596_, lean_object* v___y_2597_, lean_object* v___y_2598_){
_start:
{
lean_object* v_res_2599_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8(v_00_u03b1_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, v___y_2596_, v___y_2597_);
v_res_2599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2599_, 0, _res.v0);
}
lean_dec(v___y_2597_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2595_);
lean_dec_ref(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec_ref(v___y_2592_);
return v_res_2599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7(lean_object* v_00_u03b1_2600_, lean_object* v_msg_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v_msg_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___boxed(lean_object* v_00_u03b1_2611_, lean_object* v_msg_2612_, lean_object* v___y_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_){
_start:
{
lean_object* v_res_2620_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7(v_00_u03b1_2611_, v_msg_2612_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_);
v_res_2620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2620_, 0, _res.v0);
}
lean_dec(v___y_2618_);
lean_dec_ref(v___y_2617_);
lean_dec(v___y_2616_);
lean_dec_ref(v___y_2615_);
lean_dec(v___y_2614_);
lean_dec_ref(v___y_2613_);
return v_res_2620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8(lean_object* v_msgData_2621_, lean_object* v_macroStack_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___redArg(v_msgData_2621_, v_macroStack_2622_, v___y_2627_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8___boxed(lean_object* v_msgData_2632_, lean_object* v_macroStack_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_){
_start:
{
lean_object* v_res_2641_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7_spec__8(v_msgData_2632_, v_macroStack_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_);
v_res_2641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2641_, 0, _res.v0);
}
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
lean_dec(v___y_2637_);
lean_dec_ref(v___y_2636_);
lean_dec(v___y_2635_);
lean_dec_ref(v___y_2634_);
return v_res_2641_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2642_ = lean_box(0);
v___x_2643_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___closed__2));
v___x_2644_ = l_Lean_mkConst(v___x_2643_, v___x_2642_);
return v___x_2644_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2645_; lean_object* v___x_2646_; 
v___x_2645_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__0);
v___x_2646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2646_, 0, v___x_2645_);
return v___x_2646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0(lean_object* v_cfg_2647_, lean_object* v_cfgItem_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v___x_2656_; 
v___x_2656_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___closed__1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_2647_, v_cfgItem_2648_, v___x_2656_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0___boxed(lean_object* v_cfg_2659_, lean_object* v_cfgItem_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_){
_start:
{
lean_object* v_res_2668_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___lam__0(v_cfg_2659_, v_cfgItem_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v_res_2668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2668_, 0, _res.v0);
}
lean_dec(v___y_2666_);
lean_dec_ref(v___y_2665_);
lean_dec(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v___y_2662_);
lean_dec_ref(v___y_2661_);
lean_dec(v_cfgItem_2660_);
return v_res_2668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(lean_object* v_cfg_2670_, lean_object* v_init_2671_, uint8_t v_logExceptions_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_){
_start:
{
lean_object* v_onErr_2677_; lean_object* v_eval_2678_; 
v_onErr_2677_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___closed__0));
v_eval_2678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___closed__0));
if (v_logExceptions_2672_ == 0)
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_2678_, v_init_2671_, v_cfg_2670_, v_onErr_2677_, v_logExceptions_2672_, v_a_2674_, v_a_2675_);
}
else
{
uint8_t v_recover_2681_; 
v_recover_2681_ = lean_ctor_get_uint8(v_a_2673_, sizeof(void*)*1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_2678_, v_init_2671_, v_cfg_2670_, v_onErr_2677_, v_recover_2681_, v_a_2674_, v_a_2675_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg___boxed(lean_object* v_cfg_2684_, lean_object* v_init_2685_, lean_object* v_logExceptions_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_){
_start:
{
uint8_t v_logExceptions_boxed_2691_; lean_object* v_res_2692_; 
v_logExceptions_boxed_2691_ = lean_unbox(v_logExceptions_2686_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v_cfg_2684_, v_init_2685_, v_logExceptions_boxed_2691_, v_a_2687_, v_a_2688_, v_a_2689_);
v_res_2692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2692_, 0, _res.v0);
}
lean_dec(v_a_2689_);
lean_dec_ref(v_a_2688_);
lean_dec_ref(v_a_2687_);
return v_res_2692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig(lean_object* v_cfg_2693_, lean_object* v_init_2694_, uint8_t v_logExceptions_2695_, lean_object* v_a_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_, lean_object* v_a_2701_, lean_object* v_a_2702_, lean_object* v_a_2703_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___redArg(v_cfg_2693_, v_init_2694_, v_logExceptions_2695_, v_a_2696_, v_a_2702_, v_a_2703_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig___boxed(lean_object* v_cfg_2707_, lean_object* v_init_2708_, lean_object* v_logExceptions_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_){
_start:
{
uint8_t v_logExceptions_boxed_2719_; lean_object* v_res_2720_; 
v_logExceptions_boxed_2719_ = lean_unbox(v_logExceptions_2709_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideConfig(v_cfg_2707_, v_init_2708_, v_logExceptions_boxed_2719_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_, v_a_2715_, v_a_2716_, v_a_2717_);
v_res_2720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2720_, 0, _res.v0);
}
lean_dec(v_a_2717_);
lean_dec_ref(v_a_2716_);
lean_dec(v_a_2715_);
lean_dec_ref(v_a_2714_);
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
return v_res_2720_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0(lean_object* v___x_2721_, lean_object* v_ctor_2722_, lean_object* v_args_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_){
_start:
{
lean_object* v___x_2736_; uint8_t v___x_2737_; 
v___x_2736_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr___lam__0___closed__0));
v___x_2737_ = lean_string_dec_eq(v_ctor_2722_, v___x_2736_);
if (v___x_2737_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__0___redArg();
}
else
{
lean_object* v___x_2740_; lean_object* v___x_2741_; uint8_t v___x_2742_; 
v___x_2740_ = lean_array_get_size(v_args_2723_);
v___x_2741_ = lean_unsigned_to_nat(1u);
v___x_2742_ = lean_nat_dec_eq(v___x_2740_, v___x_2741_);
if (v___x_2742_ == 0)
{
lean_object* v___x_2743_; lean_object* v___y_2744_; uint8_t v___y_2745_; uint8_t v_tag_2746_; 
v___x_2743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak_evalExpr_spec__1___redArg(v___x_2743_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
v___y_2744_ = _res.v0;
v___y_2745_ = _res.v1;
}
v_tag_2746_ = 1;
struct lean_results_1 _res = {v___y_2744_, v_tag_2746_};
return _res;
}
else
{
goto v___jp_2729_;
}
}
v___jp_2729_:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___y_2732_; uint8_t v___y_2733_; 
v___x_2730_ = lean_unsigned_to_nat(0u);
v___x_2731_ = lean_array_get_borrowed(v___x_2721_, v_args_2723_, v___x_2730_);
lean_inc(v___x_2731_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig_evalExpr(v___x_2731_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
if (v___y_2733_ == 0)
{
uint8_t v_tag_2734_; 
v_tag_2734_ = 0;
struct lean_results_1 _res = {v___y_2732_, v_tag_2734_};
return _res;
}
else
{
uint8_t v_tag_2735_; 
v_tag_2735_ = 1;
struct lean_results_1 _res = {v___y_2732_, v_tag_2735_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0___boxed(lean_object* v___x_2747_, lean_object* v_ctor_2748_, lean_object* v_args_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_){
_start:
{
lean_object* v_res_2755_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0(v___x_2747_, v_ctor_2748_, v_args_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_);
v_res_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2755_, 0, _res.v0);
}
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
lean_dec(v___y_2751_);
lean_dec_ref(v___y_2750_);
lean_dec_ref(v_args_2749_);
lean_dec_ref(v_ctor_2748_);
lean_dec_ref(v___x_2747_);
return v_res_2755_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0(void){
_start:
{
lean_object* v___x_2756_; lean_object* v___f_2757_; 
v___x_2756_ = l_Lean_instInhabitedExpr;
v___f_2757_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2757_, 0, v___x_2756_);
return v___f_2757_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr(lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_, lean_object* v_a_2769_){
_start:
{
lean_object* v___f_2771_; lean_object* v___x_2772_; 
v___f_2771_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__0);
v___x_2772_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2));
return l_Lean_Elab_ConfigEval_EvalExpr_withSimpleEvalExpr___redArg(v___x_2772_, v___f_2771_, v_a_2765_, v_a_2766_, v_a_2767_, v_a_2768_, v_a_2769_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___boxed(lean_object* v_a_2775_, lean_object* v_a_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_, lean_object* v_a_2779_, lean_object* v_a_2780_){
_start:
{
lean_object* v_res_2781_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr(v_a_2775_, v_a_2776_, v_a_2777_, v_a_2778_, v_a_2779_);
v_res_2781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2781_, 0, _res.v0);
}
lean_dec(v_a_2779_);
lean_dec_ref(v_a_2778_);
lean_dec(v_a_2777_);
lean_dec_ref(v_a_2776_);
return v_res_2781_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1(void){
_start:
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; 
v___x_2783_ = lean_box(0);
v___x_2784_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2));
v___x_2785_ = l_Lean_Expr_const___override(v___x_2784_, v___x_2783_);
return v___x_2785_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2(void){
_start:
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
v___x_2786_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1);
v___x_2787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2787_, 0, v___x_2786_);
return v___x_2787_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3(void){
_start:
{
lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v___x_2788_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2);
v___x_2789_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__0));
v___x_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2790_, 0, v___x_2789_);
lean_ctor_set(v___x_2790_, 1, v___x_2788_);
return v___x_2790_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig(void){
_start:
{
lean_object* v___x_2791_; 
v___x_2791_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__3);
return v___x_2791_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0(void){
_start:
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
v___x_2792_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__1);
v___x_2793_ = l_Lean_MessageData_ofExpr(v___x_2792_);
return v___x_2793_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; 
v___x_2794_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__0);
v___x_2795_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__1);
v___x_2796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2796_, 0, v___x_2795_);
lean_ctor_set(v___x_2796_, 1, v___x_2794_);
return v___x_2796_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2(void){
_start:
{
lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2797_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_2798_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__1);
v___x_2799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2799_, 0, v___x_2798_);
lean_ctor_set(v___x_2799_, 1, v___x_2797_);
return v___x_2799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0(lean_object* v_stx_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v_ty_x3f_2808_; uint8_t v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v_toCold_2814_; lean_object* v_currRecDepth_2815_; lean_object* v_ref_2816_; uint16_t v_optionFlags_2817_; uint8_t v_suppressElabErrors_2818_; uint8_t v_checkDeprecated_2819_; uint8_t v_isRecordingDeps_2820_; uint8_t v___x_2821_; lean_object* v_ref_2822_; lean_object* v___x_2823_; lean_object* v___y_2824_; uint8_t v___y_2825_; 
v_ty_x3f_2808_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2_once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig___closed__2);
v___x_2809_ = 1;
v___x_2810_ = lean_box(0);
v___x_2811_ = lean_box(v___x_2809_);
v___x_2812_ = lean_box(v___x_2809_);
lean_inc(v_stx_2800_);
v___x_2813_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 5);
lean_closure_set(v___x_2813_, 0, v_stx_2800_);
lean_closure_set(v___x_2813_, 1, v_ty_x3f_2808_);
lean_closure_set(v___x_2813_, 2, v___x_2811_);
lean_closure_set(v___x_2813_, 3, v___x_2812_);
lean_closure_set(v___x_2813_, 4, v___x_2810_);
v_toCold_2814_ = lean_ctor_get(v_a_2805_, 0);
v_currRecDepth_2815_ = lean_ctor_get(v_a_2805_, 1);
v_ref_2816_ = lean_ctor_get(v_a_2805_, 2);
v_optionFlags_2817_ = lean_ctor_get_uint16(v_a_2805_, sizeof(void*)*3);
v_suppressElabErrors_2818_ = lean_ctor_get_uint8(v_a_2805_, sizeof(void*)*3 + 2);
v_checkDeprecated_2819_ = lean_ctor_get_uint8(v_a_2805_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2820_ = lean_ctor_get_uint8(v_a_2805_, sizeof(void*)*3 + 4);
v___x_2821_ = 1;
v_ref_2822_ = l_Lean_replaceRef(v_stx_2800_, v_ref_2816_);
lean_dec(v_stx_2800_);
lean_inc(v_currRecDepth_2815_);
lean_inc_ref(v_toCold_2814_);
v___x_2823_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2823_, 0, v_toCold_2814_);
lean_ctor_set(v___x_2823_, 1, v_currRecDepth_2815_);
lean_ctor_set(v___x_2823_, 2, v_ref_2822_);
lean_ctor_set_uint16(v___x_2823_, sizeof(void*)*3, v_optionFlags_2817_);
lean_ctor_set_uint8(v___x_2823_, sizeof(void*)*3 + 2, v_suppressElabErrors_2818_);
lean_ctor_set_uint8(v___x_2823_, sizeof(void*)*3 + 3, v_checkDeprecated_2819_);
lean_ctor_set_uint8(v___x_2823_, sizeof(void*)*3 + 4, v_isRecordingDeps_2820_);
{
struct lean_results_1 _res = l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_2813_, v___x_2821_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v___x_2823_, v_a_2806_);
v___y_2824_ = _res.v0;
v___y_2825_ = _res.v1;
}
if (v___y_2825_ == 0)
{
lean_object* v___y_2826_; uint8_t v___y_2827_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2858_; lean_object* v___y_2859_; lean_object* v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; uint8_t v___x_2887_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__6___redArg(v___y_2824_, v_a_2804_);
v___y_2826_ = _res.v0;
v___y_2827_ = _res.v1;
}
v___x_2887_ = l_Lean_Expr_hasSorry(v___y_2826_);
if (v___x_2887_ == 0)
{
v___y_2858_ = v_a_2801_;
v___y_2859_ = v_a_2802_;
v___y_2860_ = v_a_2803_;
v___y_2861_ = v_a_2804_;
v___y_2862_ = v___x_2823_;
v___y_2863_ = v_a_2806_;
goto v___jp_2857_;
}
else
{
uint8_t v___x_2888_; 
v___x_2888_ = l_Lean_Expr_hasSyntheticSorry(v___y_2826_);
if (v___x_2888_ == 0)
{
v___y_2875_ = v_a_2801_;
v___y_2876_ = v_a_2802_;
v___y_2877_ = v_a_2803_;
v___y_2878_ = v_a_2804_;
v___y_2879_ = v___x_2823_;
v___y_2880_ = v_a_2806_;
goto v___jp_2874_;
}
else
{
lean_object* v___y_2889_; uint8_t v___y_2890_; uint8_t v_tag_2891_; 
lean_dec(v___y_2826_);
lean_dec_ref_known(v___x_2823_, 3);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2889_ = _res.v0;
v___y_2890_ = _res.v1;
}
v_tag_2891_ = 1;
struct lean_results_1 _res = {v___y_2889_, v_tag_2891_};
return _res;
}
}
v___jp_2828_:
{
lean_object* v___x_2835_; lean_object* v___y_2836_; uint8_t v___y_2837_; 
v___x_2835_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v___y_2826_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr(v___y_2826_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
if (v___y_2837_ == 0)
{
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2826_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
else
{
uint8_t v___x_2838_; 
v___x_2838_ = l_Lean_Exception_isInterrupt(v___y_2836_);
if (v___x_2838_ == 0)
{
uint8_t v___x_2839_; 
lean_inc(v___y_2836_);
v___x_2839_ = l_Lean_Exception_isRuntime(v___y_2836_);
if (v___x_2839_ == 0)
{
if (lean_obj_tag(v___y_2836_) == 0)
{
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2826_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
else
{
lean_object* v_id_2840_; uint8_t v___x_2841_; 
v_id_2840_ = lean_ctor_get(v___y_2836_, 0);
v___x_2841_ = l_Lean_instBEqInternalExceptionId_beq(v___x_2835_, v_id_2840_);
if (v___x_2841_ == 0)
{
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2826_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
else
{
lean_object* v___x_2843_; uint8_t v_isShared_2844_; uint8_t v_isSharedCheck_2854_; 
v_isSharedCheck_2854_ = !lean_is_exclusive(v___y_2836_);
if (v_isSharedCheck_2854_ == 0)
{
lean_object* v_unused_2855_; lean_object* v_unused_2856_; 
v_unused_2855_ = lean_ctor_get(v___y_2836_, 1);
lean_dec(v_unused_2855_);
v_unused_2856_ = lean_ctor_get(v___y_2836_, 0);
lean_dec(v_unused_2856_);
v___x_2843_ = v___y_2836_;
v_isShared_2844_ = v_isSharedCheck_2854_;
goto v_resetjp_2842_;
}
else
{
lean_dec(v___y_2836_);
v___x_2843_ = lean_box(0);
v_isShared_2844_ = v_isSharedCheck_2854_;
goto v_resetjp_2842_;
}
v_resetjp_2842_:
{
lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___x_2847_; lean_object* v___x_2849_; 
v___x_2845_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___closed__2);
v___x_2846_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__8);
v___x_2847_ = l_Lean_indentExpr(v___y_2826_);
if (v_isShared_2844_ == 0)
{
lean_ctor_set_tag(v___x_2843_, 8);
lean_ctor_set(v___x_2843_, 1, v___x_2847_);
lean_ctor_set(v___x_2843_, 0, v___x_2846_);
v___x_2849_ = v___x_2843_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2846_);
lean_ctor_set(v_reuseFailAlloc_2853_, 1, v___x_2847_);
v___x_2849_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2848_;
}
v_reusejp_2848_:
{
lean_object* v___x_2850_; lean_object* v___y_2851_; uint8_t v___y_2852_; 
v___x_2850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2850_, 0, v___x_2849_);
lean_ctor_set(v___x_2850_, 1, v___x_2845_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2850_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_);
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
lean_dec_ref(v___y_2833_);
struct lean_results_1 _res = {v___y_2851_, v___y_2852_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2826_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2833_);
lean_dec(v___y_2826_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
}
}
v___jp_2857_:
{
lean_object* v___y_2864_; uint8_t v___y_2865_; 
lean_inc(v___y_2826_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVars(v___y_2826_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_);
v___y_2864_ = _res.v0;
v___y_2865_ = _res.v1;
}
if (v___y_2865_ == 0)
{
lean_object* v___y_2866_; uint8_t v___y_2867_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_logUnassignedUsingErrorInfos(v___y_2864_, v___x_2810_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_);
v___y_2866_ = _res.v0;
v___y_2867_ = _res.v1;
}
lean_dec(v___y_2864_);
if (v___y_2867_ == 0)
{
uint8_t v___x_2868_; 
v___x_2868_ = lean_unbox(v___y_2866_);
lean_dec(v___y_2866_);
if (v___x_2868_ == 0)
{
v___y_2829_ = v___y_2858_;
v___y_2830_ = v___y_2859_;
v___y_2831_ = v___y_2860_;
v___y_2832_ = v___y_2861_;
v___y_2833_ = v___y_2862_;
v___y_2834_ = v___y_2863_;
goto v___jp_2828_;
}
else
{
lean_object* v___y_2869_; uint8_t v___y_2870_; uint8_t v_tag_2871_; 
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2826_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__8___redArg();
v___y_2869_ = _res.v0;
v___y_2870_ = _res.v1;
}
v_tag_2871_ = 1;
struct lean_results_1 _res = {v___y_2869_, v_tag_2871_};
return _res;
}
}
else
{
uint8_t v_tag_2872_; 
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2826_);
v_tag_2872_ = 1;
struct lean_results_1 _res = {v___y_2866_, v_tag_2872_};
return _res;
}
}
else
{
uint8_t v_tag_2873_; 
lean_dec_ref(v___y_2862_);
lean_dec(v___y_2826_);
v_tag_2873_ = 1;
struct lean_results_1 _res = {v___y_2864_, v_tag_2873_};
return _res;
}
}
v___jp_2874_:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2883_; lean_object* v___y_2884_; uint8_t v___y_2885_; uint8_t v_tag_2886_; 
v___x_2881_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__10);
v___x_2882_ = l_Lean_indentExpr(v___y_2826_);
v___x_2883_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2883_, 0, v___x_2881_);
lean_ctor_set(v___x_2883_, 1, v___x_2882_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__3_spec__7___redArg(v___x_2883_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_);
v___y_2884_ = _res.v0;
v___y_2885_ = _res.v1;
}
lean_dec_ref(v___y_2879_);
v_tag_2886_ = 1;
struct lean_results_1 _res = {v___y_2884_, v_tag_2886_};
return _res;
}
}
else
{
uint8_t v_tag_2892_; 
lean_dec_ref_known(v___x_2823_, 3);
v_tag_2892_ = 1;
struct lean_results_1 _res = {v___y_2824_, v_tag_2892_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0___boxed(lean_object* v_stx_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_){
_start:
{
lean_object* v_res_2901_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0(v_stx_2893_, v_a_2894_, v_a_2895_, v_a_2896_, v_a_2897_, v_a_2898_, v_a_2899_);
v_res_2901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2901_, 0, _res.v0);
}
lean_dec(v_a_2899_);
lean_dec_ref(v_a_2898_);
lean_dec(v_a_2897_);
lean_dec_ref(v_a_2896_);
lean_dec(v_a_2895_);
lean_dec_ref(v_a_2894_);
return v_res_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0(lean_object* v_config_2904_, lean_object* v_item_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_){
_start:
{
lean_object* v_item_2914_; lean_object* v___x_2918_; lean_object* v___y_2919_; uint8_t v___y_2920_; 
v___x_2918_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addCompletionInfo(v_item_2905_, v___x_2918_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2919_ = _res.v0;
v___y_2920_ = _res.v1;
}
if (v___y_2920_ == 0)
{
uint8_t v___x_2921_; 
lean_dec(v___y_2919_);
v___x_2921_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v_item_2905_);
if (v___x_2921_ == 0)
{
lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; uint8_t v___x_2925_; 
v___x_2922_ = l_Lean_Elab_ConfigEval_ConfigItem_getRootStr(v_item_2905_);
lean_inc_ref(v_item_2905_);
v___x_2923_ = l_Lean_Elab_ConfigEval_ConfigItem_shift(v_item_2905_);
v___x_2924_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__1));
v___x_2925_ = lean_string_dec_lt(v___x_2922_, v___x_2924_);
if (v___x_2925_ == 0)
{
lean_object* v___x_2926_; uint8_t v___x_2927_; 
v___x_2926_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__2));
v___x_2927_ = lean_string_dec_lt(v___x_2922_, v___x_2926_);
if (v___x_2927_ == 0)
{
uint8_t v___x_2928_; 
v___x_2928_ = lean_string_dec_eq(v___x_2922_, v___x_2926_);
if (v___x_2928_ == 0)
{
lean_object* v___x_2929_; uint8_t v___x_2930_; 
v___x_2929_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__3));
v___x_2930_ = lean_string_dec_eq(v___x_2922_, v___x_2929_);
if (v___x_2930_ == 0)
{
lean_object* v___x_2931_; uint8_t v___x_2932_; 
v___x_2931_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__4));
v___x_2932_ = lean_string_dec_eq(v___x_2922_, v___x_2931_);
if (v___x_2932_ == 0)
{
lean_object* v___x_2933_; uint8_t v___x_2934_; 
v___x_2933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__5));
v___x_2934_ = lean_string_dec_eq(v___x_2922_, v___x_2933_);
if (v___x_2934_ == 0)
{
lean_object* v___x_2935_; uint8_t v___x_2936_; 
v___x_2935_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2_));
v___x_2936_ = lean_string_dec_eq(v___x_2922_, v___x_2935_);
lean_dec_ref(v___x_2922_);
if (v___x_2936_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2937_; lean_object* v___y_2938_; uint8_t v___y_2939_; 
v___x_2937_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__6));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_2937_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2938_ = _res.v0;
v___y_2939_ = _res.v1;
}
if (v___y_2939_ == 0)
{
uint8_t v___x_2940_; 
lean_dec(v___y_2938_);
v___x_2940_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_2940_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_2941_; uint8_t v___y_2942_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2941_ = _res.v0;
v___y_2942_ = _res.v1;
}
if (v___y_2942_ == 0)
{
lean_object* v_timeout_2943_; uint8_t v_trimProofs_2944_; uint8_t v_binaryProofs_2945_; uint8_t v_acNf_2946_; uint8_t v_andFlattening_2947_; uint8_t v_embeddedConstraintSubst_2948_; uint8_t v_structures_2949_; uint8_t v_fixedInt_2950_; uint8_t v_enums_2951_; uint8_t v_graphviz_2952_; lean_object* v_maxSteps_2953_; uint8_t v_shortCircuit_2954_; uint8_t v_solverMode_2955_; lean_object* v_cegarRounds_2956_; uint8_t v_epr_2957_; uint8_t v_eprSymBreak_2958_; uint8_t v_eprProjections_2959_; uint8_t v_eprRepairStratification_2960_; lean_object* v___x_2962_; uint8_t v_isShared_2963_; uint8_t v_isSharedCheck_2969_; 
v_timeout_2943_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_2944_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_2945_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_2946_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_2947_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2948_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_2949_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_2950_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_2951_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_2952_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_2953_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_2954_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_2955_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_cegarRounds_2956_ = lean_ctor_get(v_config_2904_, 2);
v_epr_2957_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_2958_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_2959_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2960_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_2969_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_2969_ == 0)
{
v___x_2962_ = v_config_2904_;
v_isShared_2963_ = v_isSharedCheck_2969_;
goto v_resetjp_2961_;
}
else
{
lean_inc(v_cegarRounds_2956_);
lean_inc(v_maxSteps_2953_);
lean_inc(v_timeout_2943_);
lean_dec(v_config_2904_);
v___x_2962_ = lean_box(0);
v_isShared_2963_ = v_isSharedCheck_2969_;
goto v_resetjp_2961_;
}
v_resetjp_2961_:
{
lean_object* v___x_2965_; 
if (v_isShared_2963_ == 0)
{
v___x_2965_ = v___x_2962_;
goto v_reusejp_2964_;
}
else
{
lean_object* v_reuseFailAlloc_2968_; 
v_reuseFailAlloc_2968_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_2968_, 0, v_timeout_2943_);
lean_ctor_set(v_reuseFailAlloc_2968_, 1, v_maxSteps_2953_);
lean_ctor_set(v_reuseFailAlloc_2968_, 2, v_cegarRounds_2956_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3, v_trimProofs_2944_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 1, v_binaryProofs_2945_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 2, v_acNf_2946_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 3, v_andFlattening_2947_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2948_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 5, v_structures_2949_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 6, v_fixedInt_2950_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 7, v_enums_2951_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 8, v_graphviz_2952_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 9, v_shortCircuit_2954_);
lean_ctor_set_uint8(v_reuseFailAlloc_2968_, sizeof(void*)*3 + 10, v_solverMode_2955_);
v___x_2965_ = v_reuseFailAlloc_2968_;
goto v_reusejp_2964_;
}
v_reusejp_2964_:
{
uint8_t v___x_2966_; uint8_t v_tag_2967_; 
v___x_2966_ = lean_unbox(v___y_2941_);
lean_dec(v___y_2941_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*3 + 11, v___x_2966_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*3 + 12, v_epr_2957_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*3 + 13, v_eprSymBreak_2958_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*3 + 14, v_eprProjections_2959_);
lean_ctor_set_uint8(v___x_2965_, sizeof(void*)*3 + 15, v_eprRepairStratification_2960_);
v_tag_2967_ = 0;
struct lean_results_1 _res = {v___x_2965_, v_tag_2967_};
return _res;
}
}
}
else
{
uint8_t v_tag_2970_; 
lean_dec_ref(v_config_2904_);
v_tag_2970_ = 1;
struct lean_results_1 _res = {v___y_2941_, v_tag_2970_};
return _res;
}
}
}
else
{
uint8_t v_tag_2971_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_2971_ = 1;
struct lean_results_1 _res = {v___y_2938_, v_tag_2971_};
return _res;
}
}
}
else
{
lean_object* v___x_2972_; lean_object* v___y_2973_; uint8_t v___y_2974_; 
lean_dec_ref(v___x_2922_);
v___x_2972_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__7));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_2972_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2973_ = _res.v0;
v___y_2974_ = _res.v1;
}
if (v___y_2974_ == 0)
{
uint8_t v___x_2975_; 
lean_dec(v___y_2973_);
v___x_2975_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_2975_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v_timeout_2978_; uint8_t v_binaryProofs_2979_; uint8_t v_acNf_2980_; uint8_t v_andFlattening_2981_; uint8_t v_embeddedConstraintSubst_2982_; uint8_t v_structures_2983_; uint8_t v_fixedInt_2984_; uint8_t v_enums_2985_; uint8_t v_graphviz_2986_; lean_object* v_maxSteps_2987_; uint8_t v_shortCircuit_2988_; uint8_t v_solverMode_2989_; uint8_t v_uf_2990_; lean_object* v_cegarRounds_2991_; uint8_t v_epr_2992_; uint8_t v_eprSymBreak_2993_; uint8_t v_eprProjections_2994_; uint8_t v_eprRepairStratification_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3004_; 
v_timeout_2978_ = lean_ctor_get(v_config_2904_, 0);
v_binaryProofs_2979_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_2980_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_2981_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_2982_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_2983_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_2984_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_2985_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_2986_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_2987_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_2988_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_2989_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_2990_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_2991_ = lean_ctor_get(v_config_2904_, 2);
v_epr_2992_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_2993_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_2994_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_2995_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3004_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3004_ == 0)
{
v___x_2997_ = v_config_2904_;
v_isShared_2998_ = v_isSharedCheck_3004_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_cegarRounds_2991_);
lean_inc(v_maxSteps_2987_);
lean_inc(v_timeout_2978_);
lean_dec(v_config_2904_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3004_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_3000_; 
if (v_isShared_2998_ == 0)
{
v___x_3000_ = v___x_2997_;
goto v_reusejp_2999_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v_timeout_2978_);
lean_ctor_set(v_reuseFailAlloc_3003_, 1, v_maxSteps_2987_);
lean_ctor_set(v_reuseFailAlloc_3003_, 2, v_cegarRounds_2991_);
v___x_3000_ = v_reuseFailAlloc_3003_;
goto v_reusejp_2999_;
}
v_reusejp_2999_:
{
uint8_t v___x_3001_; uint8_t v_tag_3002_; 
v___x_3001_ = lean_unbox(v___y_2976_);
lean_dec(v___y_2976_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3, v___x_3001_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 1, v_binaryProofs_2979_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 2, v_acNf_2980_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 3, v_andFlattening_2981_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_2982_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 5, v_structures_2983_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 6, v_fixedInt_2984_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 7, v_enums_2985_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 8, v_graphviz_2986_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 9, v_shortCircuit_2988_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 10, v_solverMode_2989_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 11, v_uf_2990_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 12, v_epr_2992_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 13, v_eprSymBreak_2993_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 14, v_eprProjections_2994_);
lean_ctor_set_uint8(v___x_3000_, sizeof(void*)*3 + 15, v_eprRepairStratification_2995_);
v_tag_3002_ = 0;
struct lean_results_1 _res = {v___x_3000_, v_tag_3002_};
return _res;
}
}
}
else
{
uint8_t v_tag_3005_; 
lean_dec_ref(v_config_2904_);
v_tag_3005_ = 1;
struct lean_results_1 _res = {v___y_2976_, v_tag_3005_};
return _res;
}
}
}
else
{
uint8_t v_tag_3006_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3006_ = 1;
struct lean_results_1 _res = {v___y_2973_, v_tag_3006_};
return _res;
}
}
}
else
{
lean_object* v___x_3007_; lean_object* v___y_3008_; uint8_t v___y_3009_; 
lean_dec_ref(v___x_2922_);
v___x_3007_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__8));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3007_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3008_ = _res.v0;
v___y_3009_ = _res.v1;
}
if (v___y_3009_ == 0)
{
uint8_t v___x_3010_; 
lean_dec(v___y_3008_);
v___x_3010_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3010_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3011_; uint8_t v___y_3012_; 
lean_dec_ref(v___x_2923_);
lean_inc_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
lean_object* v_value_3013_; lean_object* v___y_3014_; uint8_t v___y_3015_; 
lean_dec(v___y_3011_);
v_value_3013_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3013_);
lean_dec_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_3013_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3014_ = _res.v0;
v___y_3015_ = _res.v1;
}
if (v___y_3015_ == 0)
{
uint8_t v_trimProofs_3016_; uint8_t v_binaryProofs_3017_; uint8_t v_acNf_3018_; uint8_t v_andFlattening_3019_; uint8_t v_embeddedConstraintSubst_3020_; uint8_t v_structures_3021_; uint8_t v_fixedInt_3022_; uint8_t v_enums_3023_; uint8_t v_graphviz_3024_; lean_object* v_maxSteps_3025_; uint8_t v_shortCircuit_3026_; uint8_t v_solverMode_3027_; uint8_t v_uf_3028_; lean_object* v_cegarRounds_3029_; uint8_t v_epr_3030_; uint8_t v_eprSymBreak_3031_; uint8_t v_eprProjections_3032_; uint8_t v_eprRepairStratification_3033_; lean_object* v___x_3035_; uint8_t v_isShared_3036_; uint8_t v_isSharedCheck_3041_; 
v_trimProofs_3016_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3017_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3018_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3019_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3020_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3021_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3022_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3023_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3024_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3025_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3026_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3027_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3028_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3029_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3030_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3031_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3032_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3033_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3041_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3041_ == 0)
{
lean_object* v_unused_3042_; 
v_unused_3042_ = lean_ctor_get(v_config_2904_, 0);
lean_dec(v_unused_3042_);
v___x_3035_ = v_config_2904_;
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
else
{
lean_inc(v_cegarRounds_3029_);
lean_inc(v_maxSteps_3025_);
lean_dec(v_config_2904_);
v___x_3035_ = lean_box(0);
v_isShared_3036_ = v_isSharedCheck_3041_;
goto v_resetjp_3034_;
}
v_resetjp_3034_:
{
lean_object* v___x_3038_; 
if (v_isShared_3036_ == 0)
{
lean_ctor_set(v___x_3035_, 0, v___y_3014_);
v___x_3038_ = v___x_3035_;
goto v_reusejp_3037_;
}
else
{
lean_object* v_reuseFailAlloc_3040_; 
v_reuseFailAlloc_3040_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3040_, 0, v___y_3014_);
lean_ctor_set(v_reuseFailAlloc_3040_, 1, v_maxSteps_3025_);
lean_ctor_set(v_reuseFailAlloc_3040_, 2, v_cegarRounds_3029_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3, v_trimProofs_3016_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 1, v_binaryProofs_3017_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 2, v_acNf_3018_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 3, v_andFlattening_3019_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3020_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 5, v_structures_3021_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 6, v_fixedInt_3022_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 7, v_enums_3023_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 8, v_graphviz_3024_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 9, v_shortCircuit_3026_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 10, v_solverMode_3027_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 11, v_uf_3028_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 12, v_epr_3030_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 13, v_eprSymBreak_3031_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 14, v_eprProjections_3032_);
lean_ctor_set_uint8(v_reuseFailAlloc_3040_, sizeof(void*)*3 + 15, v_eprRepairStratification_3033_);
v___x_3038_ = v_reuseFailAlloc_3040_;
goto v_reusejp_3037_;
}
v_reusejp_3037_:
{
uint8_t v_tag_3039_; 
v_tag_3039_ = 0;
struct lean_results_1 _res = {v___x_3038_, v_tag_3039_};
return _res;
}
}
}
else
{
uint8_t v_tag_3043_; 
lean_dec_ref(v_config_2904_);
v_tag_3043_ = 1;
struct lean_results_1 _res = {v___y_3014_, v_tag_3043_};
return _res;
}
}
else
{
uint8_t v_tag_3044_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3044_ = 1;
struct lean_results_1 _res = {v___y_3011_, v_tag_3044_};
return _res;
}
}
}
else
{
uint8_t v_tag_3045_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3045_ = 1;
struct lean_results_1 _res = {v___y_3008_, v_tag_3045_};
return _res;
}
}
}
else
{
lean_object* v___x_3046_; lean_object* v___y_3047_; uint8_t v___y_3048_; 
lean_dec_ref(v___x_2922_);
v___x_3046_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__9));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3046_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3047_ = _res.v0;
v___y_3048_ = _res.v1;
}
if (v___y_3048_ == 0)
{
uint8_t v___x_3049_; 
lean_dec(v___y_3047_);
v___x_3049_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3049_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3050_; uint8_t v___y_3051_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3050_ = _res.v0;
v___y_3051_ = _res.v1;
}
if (v___y_3051_ == 0)
{
lean_object* v_timeout_3052_; uint8_t v_trimProofs_3053_; uint8_t v_binaryProofs_3054_; uint8_t v_acNf_3055_; uint8_t v_andFlattening_3056_; uint8_t v_embeddedConstraintSubst_3057_; uint8_t v_fixedInt_3058_; uint8_t v_enums_3059_; uint8_t v_graphviz_3060_; lean_object* v_maxSteps_3061_; uint8_t v_shortCircuit_3062_; uint8_t v_solverMode_3063_; uint8_t v_uf_3064_; lean_object* v_cegarRounds_3065_; uint8_t v_epr_3066_; uint8_t v_eprSymBreak_3067_; uint8_t v_eprProjections_3068_; uint8_t v_eprRepairStratification_3069_; lean_object* v___x_3071_; uint8_t v_isShared_3072_; uint8_t v_isSharedCheck_3078_; 
v_timeout_3052_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3053_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3054_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3055_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3056_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3057_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_fixedInt_3058_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3059_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3060_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3061_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3062_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3063_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3064_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3065_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3066_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3067_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3068_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3069_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3078_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3078_ == 0)
{
v___x_3071_ = v_config_2904_;
v_isShared_3072_ = v_isSharedCheck_3078_;
goto v_resetjp_3070_;
}
else
{
lean_inc(v_cegarRounds_3065_);
lean_inc(v_maxSteps_3061_);
lean_inc(v_timeout_3052_);
lean_dec(v_config_2904_);
v___x_3071_ = lean_box(0);
v_isShared_3072_ = v_isSharedCheck_3078_;
goto v_resetjp_3070_;
}
v_resetjp_3070_:
{
lean_object* v___x_3074_; 
if (v_isShared_3072_ == 0)
{
v___x_3074_ = v___x_3071_;
goto v_reusejp_3073_;
}
else
{
lean_object* v_reuseFailAlloc_3077_; 
v_reuseFailAlloc_3077_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3077_, 0, v_timeout_3052_);
lean_ctor_set(v_reuseFailAlloc_3077_, 1, v_maxSteps_3061_);
lean_ctor_set(v_reuseFailAlloc_3077_, 2, v_cegarRounds_3065_);
lean_ctor_set_uint8(v_reuseFailAlloc_3077_, sizeof(void*)*3, v_trimProofs_3053_);
lean_ctor_set_uint8(v_reuseFailAlloc_3077_, sizeof(void*)*3 + 1, v_binaryProofs_3054_);
lean_ctor_set_uint8(v_reuseFailAlloc_3077_, sizeof(void*)*3 + 2, v_acNf_3055_);
lean_ctor_set_uint8(v_reuseFailAlloc_3077_, sizeof(void*)*3 + 3, v_andFlattening_3056_);
lean_ctor_set_uint8(v_reuseFailAlloc_3077_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3057_);
v___x_3074_ = v_reuseFailAlloc_3077_;
goto v_reusejp_3073_;
}
v_reusejp_3073_:
{
uint8_t v___x_3075_; uint8_t v_tag_3076_; 
v___x_3075_ = lean_unbox(v___y_3050_);
lean_dec(v___y_3050_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 5, v___x_3075_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 6, v_fixedInt_3058_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 7, v_enums_3059_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 8, v_graphviz_3060_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 9, v_shortCircuit_3062_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 10, v_solverMode_3063_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 11, v_uf_3064_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 12, v_epr_3066_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 13, v_eprSymBreak_3067_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 14, v_eprProjections_3068_);
lean_ctor_set_uint8(v___x_3074_, sizeof(void*)*3 + 15, v_eprRepairStratification_3069_);
v_tag_3076_ = 0;
struct lean_results_1 _res = {v___x_3074_, v_tag_3076_};
return _res;
}
}
}
else
{
uint8_t v_tag_3079_; 
lean_dec_ref(v_config_2904_);
v_tag_3079_ = 1;
struct lean_results_1 _res = {v___y_3050_, v_tag_3079_};
return _res;
}
}
}
else
{
uint8_t v_tag_3080_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3080_ = 1;
struct lean_results_1 _res = {v___y_3047_, v_tag_3080_};
return _res;
}
}
}
else
{
lean_object* v___x_3081_; lean_object* v___y_3082_; uint8_t v___y_3083_; 
lean_dec_ref(v___x_2922_);
v___x_3081_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__10));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3081_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3082_ = _res.v0;
v___y_3083_ = _res.v1;
}
if (v___y_3083_ == 0)
{
uint8_t v___x_3084_; 
lean_dec(v___y_3082_);
v___x_3084_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3084_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3085_; uint8_t v___y_3086_; 
lean_dec_ref(v___x_2923_);
lean_inc_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3085_ = _res.v0;
v___y_3086_ = _res.v1;
}
if (v___y_3086_ == 0)
{
lean_object* v_value_3087_; lean_object* v___y_3088_; uint8_t v___y_3089_; 
lean_dec(v___y_3085_);
v_value_3087_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3087_);
lean_dec_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1(v_value_3087_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3088_ = _res.v0;
v___y_3089_ = _res.v1;
}
if (v___y_3089_ == 0)
{
lean_object* v_timeout_3090_; uint8_t v_trimProofs_3091_; uint8_t v_binaryProofs_3092_; uint8_t v_acNf_3093_; uint8_t v_andFlattening_3094_; uint8_t v_embeddedConstraintSubst_3095_; uint8_t v_structures_3096_; uint8_t v_fixedInt_3097_; uint8_t v_enums_3098_; uint8_t v_graphviz_3099_; lean_object* v_maxSteps_3100_; uint8_t v_shortCircuit_3101_; uint8_t v_uf_3102_; lean_object* v_cegarRounds_3103_; uint8_t v_epr_3104_; uint8_t v_eprSymBreak_3105_; uint8_t v_eprProjections_3106_; uint8_t v_eprRepairStratification_3107_; lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3116_; 
v_timeout_3090_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3091_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3092_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3093_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3094_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3095_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3096_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3097_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3098_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3099_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3100_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3101_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_uf_3102_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3103_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3104_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3105_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3106_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3107_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3116_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3116_ == 0)
{
v___x_3109_ = v_config_2904_;
v_isShared_3110_ = v_isSharedCheck_3116_;
goto v_resetjp_3108_;
}
else
{
lean_inc(v_cegarRounds_3103_);
lean_inc(v_maxSteps_3100_);
lean_inc(v_timeout_3090_);
lean_dec(v_config_2904_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3116_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
lean_object* v___x_3112_; 
if (v_isShared_3110_ == 0)
{
v___x_3112_ = v___x_3109_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3115_; 
v_reuseFailAlloc_3115_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3115_, 0, v_timeout_3090_);
lean_ctor_set(v_reuseFailAlloc_3115_, 1, v_maxSteps_3100_);
lean_ctor_set(v_reuseFailAlloc_3115_, 2, v_cegarRounds_3103_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3, v_trimProofs_3091_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 1, v_binaryProofs_3092_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 2, v_acNf_3093_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 3, v_andFlattening_3094_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3095_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 5, v_structures_3096_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 6, v_fixedInt_3097_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 7, v_enums_3098_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 8, v_graphviz_3099_);
lean_ctor_set_uint8(v_reuseFailAlloc_3115_, sizeof(void*)*3 + 9, v_shortCircuit_3101_);
v___x_3112_ = v_reuseFailAlloc_3115_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
uint8_t v___x_3113_; uint8_t v_tag_3114_; 
v___x_3113_ = lean_unbox(v___y_3088_);
lean_dec(v___y_3088_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 10, v___x_3113_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 11, v_uf_3102_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 12, v_epr_3104_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 13, v_eprSymBreak_3105_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 14, v_eprProjections_3106_);
lean_ctor_set_uint8(v___x_3112_, sizeof(void*)*3 + 15, v_eprRepairStratification_3107_);
v_tag_3114_ = 0;
struct lean_results_1 _res = {v___x_3112_, v_tag_3114_};
return _res;
}
}
}
else
{
uint8_t v_tag_3117_; 
lean_dec_ref(v_config_2904_);
v_tag_3117_ = 1;
struct lean_results_1 _res = {v___y_3088_, v_tag_3117_};
return _res;
}
}
else
{
uint8_t v_tag_3118_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3118_ = 1;
struct lean_results_1 _res = {v___y_3085_, v_tag_3118_};
return _res;
}
}
}
else
{
uint8_t v_tag_3119_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3119_ = 1;
struct lean_results_1 _res = {v___y_3082_, v_tag_3119_};
return _res;
}
}
}
else
{
uint8_t v___x_3120_; 
v___x_3120_ = lean_string_dec_eq(v___x_2922_, v___x_2924_);
if (v___x_3120_ == 0)
{
lean_object* v___x_3121_; uint8_t v___x_3122_; 
v___x_3121_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__11));
v___x_3122_ = lean_string_dec_eq(v___x_2922_, v___x_3121_);
if (v___x_3122_ == 0)
{
lean_object* v___x_3123_; uint8_t v___x_3124_; 
v___x_3123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__12));
v___x_3124_ = lean_string_dec_eq(v___x_2922_, v___x_3123_);
if (v___x_3124_ == 0)
{
lean_object* v___x_3125_; uint8_t v___x_3126_; 
v___x_3125_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__13));
v___x_3126_ = lean_string_dec_eq(v___x_2922_, v___x_3125_);
if (v___x_3126_ == 0)
{
lean_object* v___x_3127_; uint8_t v___x_3128_; 
v___x_3127_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__14));
v___x_3128_ = lean_string_dec_eq(v___x_2922_, v___x_3127_);
lean_dec_ref(v___x_2922_);
if (v___x_3128_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_3129_; lean_object* v___y_3130_; uint8_t v___y_3131_; 
v___x_3129_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__15));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3129_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3130_ = _res.v0;
v___y_3131_ = _res.v1;
}
if (v___y_3131_ == 0)
{
uint8_t v___x_3132_; 
lean_dec(v___y_3130_);
v___x_3132_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3132_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3133_; uint8_t v___y_3134_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3133_ = _res.v0;
v___y_3134_ = _res.v1;
}
if (v___y_3134_ == 0)
{
lean_object* v_timeout_3135_; uint8_t v_trimProofs_3136_; uint8_t v_binaryProofs_3137_; uint8_t v_acNf_3138_; uint8_t v_andFlattening_3139_; uint8_t v_embeddedConstraintSubst_3140_; uint8_t v_structures_3141_; uint8_t v_fixedInt_3142_; uint8_t v_enums_3143_; uint8_t v_graphviz_3144_; lean_object* v_maxSteps_3145_; uint8_t v_solverMode_3146_; uint8_t v_uf_3147_; lean_object* v_cegarRounds_3148_; uint8_t v_epr_3149_; uint8_t v_eprSymBreak_3150_; uint8_t v_eprProjections_3151_; uint8_t v_eprRepairStratification_3152_; lean_object* v___x_3154_; uint8_t v_isShared_3155_; uint8_t v_isSharedCheck_3161_; 
v_timeout_3135_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3136_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3137_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3138_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3139_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3140_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3141_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3142_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3143_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3144_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3145_ = lean_ctor_get(v_config_2904_, 1);
v_solverMode_3146_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3147_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3148_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3149_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3150_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3151_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3152_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3161_ == 0)
{
v___x_3154_ = v_config_2904_;
v_isShared_3155_ = v_isSharedCheck_3161_;
goto v_resetjp_3153_;
}
else
{
lean_inc(v_cegarRounds_3148_);
lean_inc(v_maxSteps_3145_);
lean_inc(v_timeout_3135_);
lean_dec(v_config_2904_);
v___x_3154_ = lean_box(0);
v_isShared_3155_ = v_isSharedCheck_3161_;
goto v_resetjp_3153_;
}
v_resetjp_3153_:
{
lean_object* v___x_3157_; 
if (v_isShared_3155_ == 0)
{
v___x_3157_ = v___x_3154_;
goto v_reusejp_3156_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v_timeout_3135_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v_maxSteps_3145_);
lean_ctor_set(v_reuseFailAlloc_3160_, 2, v_cegarRounds_3148_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3, v_trimProofs_3136_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 1, v_binaryProofs_3137_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 2, v_acNf_3138_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 3, v_andFlattening_3139_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3140_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 5, v_structures_3141_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 6, v_fixedInt_3142_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 7, v_enums_3143_);
lean_ctor_set_uint8(v_reuseFailAlloc_3160_, sizeof(void*)*3 + 8, v_graphviz_3144_);
v___x_3157_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3156_;
}
v_reusejp_3156_:
{
uint8_t v___x_3158_; uint8_t v_tag_3159_; 
v___x_3158_ = lean_unbox(v___y_3133_);
lean_dec(v___y_3133_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 9, v___x_3158_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 10, v_solverMode_3146_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 11, v_uf_3147_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 12, v_epr_3149_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 13, v_eprSymBreak_3150_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 14, v_eprProjections_3151_);
lean_ctor_set_uint8(v___x_3157_, sizeof(void*)*3 + 15, v_eprRepairStratification_3152_);
v_tag_3159_ = 0;
struct lean_results_1 _res = {v___x_3157_, v_tag_3159_};
return _res;
}
}
}
else
{
uint8_t v_tag_3162_; 
lean_dec_ref(v_config_2904_);
v_tag_3162_ = 1;
struct lean_results_1 _res = {v___y_3133_, v_tag_3162_};
return _res;
}
}
}
else
{
uint8_t v_tag_3163_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3163_ = 1;
struct lean_results_1 _res = {v___y_3130_, v_tag_3163_};
return _res;
}
}
}
else
{
lean_object* v___x_3164_; lean_object* v___y_3165_; uint8_t v___y_3166_; 
lean_dec_ref(v___x_2922_);
v___x_3164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__16));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3164_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3165_ = _res.v0;
v___y_3166_ = _res.v1;
}
if (v___y_3166_ == 0)
{
uint8_t v___x_3167_; 
lean_dec(v___y_3165_);
v___x_3167_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3167_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3168_; uint8_t v___y_3169_; 
lean_dec_ref(v___x_2923_);
lean_inc_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3168_ = _res.v0;
v___y_3169_ = _res.v1;
}
if (v___y_3169_ == 0)
{
lean_object* v_value_3170_; lean_object* v___y_3171_; uint8_t v___y_3172_; 
lean_dec(v___y_3168_);
v_value_3170_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3170_);
lean_dec_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_3170_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3171_ = _res.v0;
v___y_3172_ = _res.v1;
}
if (v___y_3172_ == 0)
{
lean_object* v_timeout_3173_; uint8_t v_trimProofs_3174_; uint8_t v_binaryProofs_3175_; uint8_t v_acNf_3176_; uint8_t v_andFlattening_3177_; uint8_t v_embeddedConstraintSubst_3178_; uint8_t v_structures_3179_; uint8_t v_fixedInt_3180_; uint8_t v_enums_3181_; uint8_t v_graphviz_3182_; uint8_t v_shortCircuit_3183_; uint8_t v_solverMode_3184_; uint8_t v_uf_3185_; lean_object* v_cegarRounds_3186_; uint8_t v_epr_3187_; uint8_t v_eprSymBreak_3188_; uint8_t v_eprProjections_3189_; uint8_t v_eprRepairStratification_3190_; lean_object* v___x_3192_; uint8_t v_isShared_3193_; uint8_t v_isSharedCheck_3198_; 
v_timeout_3173_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3174_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3175_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3176_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3177_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3178_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3179_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3180_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3181_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3182_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_shortCircuit_3183_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3184_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3185_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3186_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3187_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3188_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3189_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3190_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3198_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3198_ == 0)
{
lean_object* v_unused_3199_; 
v_unused_3199_ = lean_ctor_get(v_config_2904_, 1);
lean_dec(v_unused_3199_);
v___x_3192_ = v_config_2904_;
v_isShared_3193_ = v_isSharedCheck_3198_;
goto v_resetjp_3191_;
}
else
{
lean_inc(v_cegarRounds_3186_);
lean_inc(v_timeout_3173_);
lean_dec(v_config_2904_);
v___x_3192_ = lean_box(0);
v_isShared_3193_ = v_isSharedCheck_3198_;
goto v_resetjp_3191_;
}
v_resetjp_3191_:
{
lean_object* v___x_3195_; 
if (v_isShared_3193_ == 0)
{
lean_ctor_set(v___x_3192_, 1, v___y_3171_);
v___x_3195_ = v___x_3192_;
goto v_reusejp_3194_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v_timeout_3173_);
lean_ctor_set(v_reuseFailAlloc_3197_, 1, v___y_3171_);
lean_ctor_set(v_reuseFailAlloc_3197_, 2, v_cegarRounds_3186_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3, v_trimProofs_3174_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 1, v_binaryProofs_3175_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 2, v_acNf_3176_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 3, v_andFlattening_3177_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3178_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 5, v_structures_3179_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 6, v_fixedInt_3180_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 7, v_enums_3181_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 8, v_graphviz_3182_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 9, v_shortCircuit_3183_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 10, v_solverMode_3184_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 11, v_uf_3185_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 12, v_epr_3187_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 13, v_eprSymBreak_3188_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 14, v_eprProjections_3189_);
lean_ctor_set_uint8(v_reuseFailAlloc_3197_, sizeof(void*)*3 + 15, v_eprRepairStratification_3190_);
v___x_3195_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3194_;
}
v_reusejp_3194_:
{
uint8_t v_tag_3196_; 
v_tag_3196_ = 0;
struct lean_results_1 _res = {v___x_3195_, v_tag_3196_};
return _res;
}
}
}
else
{
uint8_t v_tag_3200_; 
lean_dec_ref(v_config_2904_);
v_tag_3200_ = 1;
struct lean_results_1 _res = {v___y_3171_, v_tag_3200_};
return _res;
}
}
else
{
uint8_t v_tag_3201_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3201_ = 1;
struct lean_results_1 _res = {v___y_3168_, v_tag_3201_};
return _res;
}
}
}
else
{
uint8_t v_tag_3202_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3202_ = 1;
struct lean_results_1 _res = {v___y_3165_, v_tag_3202_};
return _res;
}
}
}
else
{
lean_object* v___x_3203_; lean_object* v___y_3204_; uint8_t v___y_3205_; 
lean_dec_ref(v___x_2922_);
v___x_3203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__17));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3203_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3204_ = _res.v0;
v___y_3205_ = _res.v1;
}
if (v___y_3205_ == 0)
{
uint8_t v___x_3206_; 
lean_dec(v___y_3204_);
v___x_3206_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3206_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3207_; uint8_t v___y_3208_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3207_ = _res.v0;
v___y_3208_ = _res.v1;
}
if (v___y_3208_ == 0)
{
lean_object* v_timeout_3209_; uint8_t v_trimProofs_3210_; uint8_t v_binaryProofs_3211_; uint8_t v_acNf_3212_; uint8_t v_andFlattening_3213_; uint8_t v_embeddedConstraintSubst_3214_; uint8_t v_structures_3215_; uint8_t v_fixedInt_3216_; uint8_t v_enums_3217_; lean_object* v_maxSteps_3218_; uint8_t v_shortCircuit_3219_; uint8_t v_solverMode_3220_; uint8_t v_uf_3221_; lean_object* v_cegarRounds_3222_; uint8_t v_epr_3223_; uint8_t v_eprSymBreak_3224_; uint8_t v_eprProjections_3225_; uint8_t v_eprRepairStratification_3226_; lean_object* v___x_3228_; uint8_t v_isShared_3229_; uint8_t v_isSharedCheck_3235_; 
v_timeout_3209_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3210_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3211_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3212_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3213_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3214_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3215_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3216_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3217_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_maxSteps_3218_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3219_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3220_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3221_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3222_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3223_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3224_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3225_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3226_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3235_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3235_ == 0)
{
v___x_3228_ = v_config_2904_;
v_isShared_3229_ = v_isSharedCheck_3235_;
goto v_resetjp_3227_;
}
else
{
lean_inc(v_cegarRounds_3222_);
lean_inc(v_maxSteps_3218_);
lean_inc(v_timeout_3209_);
lean_dec(v_config_2904_);
v___x_3228_ = lean_box(0);
v_isShared_3229_ = v_isSharedCheck_3235_;
goto v_resetjp_3227_;
}
v_resetjp_3227_:
{
lean_object* v___x_3231_; 
if (v_isShared_3229_ == 0)
{
v___x_3231_ = v___x_3228_;
goto v_reusejp_3230_;
}
else
{
lean_object* v_reuseFailAlloc_3234_; 
v_reuseFailAlloc_3234_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3234_, 0, v_timeout_3209_);
lean_ctor_set(v_reuseFailAlloc_3234_, 1, v_maxSteps_3218_);
lean_ctor_set(v_reuseFailAlloc_3234_, 2, v_cegarRounds_3222_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3, v_trimProofs_3210_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 1, v_binaryProofs_3211_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 2, v_acNf_3212_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 3, v_andFlattening_3213_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3214_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 5, v_structures_3215_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 6, v_fixedInt_3216_);
lean_ctor_set_uint8(v_reuseFailAlloc_3234_, sizeof(void*)*3 + 7, v_enums_3217_);
v___x_3231_ = v_reuseFailAlloc_3234_;
goto v_reusejp_3230_;
}
v_reusejp_3230_:
{
uint8_t v___x_3232_; uint8_t v_tag_3233_; 
v___x_3232_ = lean_unbox(v___y_3207_);
lean_dec(v___y_3207_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 8, v___x_3232_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 9, v_shortCircuit_3219_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 10, v_solverMode_3220_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 11, v_uf_3221_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 12, v_epr_3223_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 13, v_eprSymBreak_3224_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 14, v_eprProjections_3225_);
lean_ctor_set_uint8(v___x_3231_, sizeof(void*)*3 + 15, v_eprRepairStratification_3226_);
v_tag_3233_ = 0;
struct lean_results_1 _res = {v___x_3231_, v_tag_3233_};
return _res;
}
}
}
else
{
uint8_t v_tag_3236_; 
lean_dec_ref(v_config_2904_);
v_tag_3236_ = 1;
struct lean_results_1 _res = {v___y_3207_, v_tag_3236_};
return _res;
}
}
}
else
{
uint8_t v_tag_3237_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3237_ = 1;
struct lean_results_1 _res = {v___y_3204_, v_tag_3237_};
return _res;
}
}
}
else
{
lean_object* v___x_3238_; lean_object* v___y_3239_; uint8_t v___y_3240_; 
lean_dec_ref(v___x_2922_);
v___x_3238_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__18));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3238_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3239_ = _res.v0;
v___y_3240_ = _res.v1;
}
if (v___y_3240_ == 0)
{
uint8_t v___x_3241_; 
lean_dec(v___y_3239_);
v___x_3241_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3241_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3242_; uint8_t v___y_3243_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3242_ = _res.v0;
v___y_3243_ = _res.v1;
}
if (v___y_3243_ == 0)
{
lean_object* v_timeout_3244_; uint8_t v_trimProofs_3245_; uint8_t v_binaryProofs_3246_; uint8_t v_acNf_3247_; uint8_t v_andFlattening_3248_; uint8_t v_embeddedConstraintSubst_3249_; uint8_t v_structures_3250_; uint8_t v_enums_3251_; uint8_t v_graphviz_3252_; lean_object* v_maxSteps_3253_; uint8_t v_shortCircuit_3254_; uint8_t v_solverMode_3255_; uint8_t v_uf_3256_; lean_object* v_cegarRounds_3257_; uint8_t v_epr_3258_; uint8_t v_eprSymBreak_3259_; uint8_t v_eprProjections_3260_; uint8_t v_eprRepairStratification_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3270_; 
v_timeout_3244_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3245_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3246_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3247_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3248_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3249_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3250_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_enums_3251_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3252_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3253_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3254_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3255_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3256_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3257_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3258_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3259_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3260_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3261_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3270_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3263_ = v_config_2904_;
v_isShared_3264_ = v_isSharedCheck_3270_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_cegarRounds_3257_);
lean_inc(v_maxSteps_3253_);
lean_inc(v_timeout_3244_);
lean_dec(v_config_2904_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3270_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3266_; 
if (v_isShared_3264_ == 0)
{
v___x_3266_ = v___x_3263_;
goto v_reusejp_3265_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_timeout_3244_);
lean_ctor_set(v_reuseFailAlloc_3269_, 1, v_maxSteps_3253_);
lean_ctor_set(v_reuseFailAlloc_3269_, 2, v_cegarRounds_3257_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3, v_trimProofs_3245_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3 + 1, v_binaryProofs_3246_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3 + 2, v_acNf_3247_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3 + 3, v_andFlattening_3248_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3249_);
lean_ctor_set_uint8(v_reuseFailAlloc_3269_, sizeof(void*)*3 + 5, v_structures_3250_);
v___x_3266_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3265_;
}
v_reusejp_3265_:
{
uint8_t v___x_3267_; uint8_t v_tag_3268_; 
v___x_3267_ = lean_unbox(v___y_3242_);
lean_dec(v___y_3242_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 6, v___x_3267_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 7, v_enums_3251_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 8, v_graphviz_3252_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 9, v_shortCircuit_3254_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 10, v_solverMode_3255_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 11, v_uf_3256_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 12, v_epr_3258_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 13, v_eprSymBreak_3259_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 14, v_eprProjections_3260_);
lean_ctor_set_uint8(v___x_3266_, sizeof(void*)*3 + 15, v_eprRepairStratification_3261_);
v_tag_3268_ = 0;
struct lean_results_1 _res = {v___x_3266_, v_tag_3268_};
return _res;
}
}
}
else
{
uint8_t v_tag_3271_; 
lean_dec_ref(v_config_2904_);
v_tag_3271_ = 1;
struct lean_results_1 _res = {v___y_3242_, v_tag_3271_};
return _res;
}
}
}
else
{
uint8_t v_tag_3272_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3272_ = 1;
struct lean_results_1 _res = {v___y_3239_, v_tag_3272_};
return _res;
}
}
}
else
{
lean_object* v___x_3273_; lean_object* v___y_3274_; uint8_t v___y_3275_; 
lean_dec_ref(v___x_2922_);
v___x_3273_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__19));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3273_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3274_ = _res.v0;
v___y_3275_ = _res.v1;
}
if (v___y_3275_ == 0)
{
uint8_t v___x_3276_; 
lean_dec(v___y_3274_);
v___x_3276_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3276_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3277_; uint8_t v___y_3278_; 
lean_dec_ref(v___x_2923_);
lean_inc_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3277_ = _res.v0;
v___y_3278_ = _res.v1;
}
if (v___y_3278_ == 0)
{
lean_object* v_value_3279_; lean_object* v___y_3280_; uint8_t v___y_3281_; 
lean_dec(v___y_3277_);
v_value_3279_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3279_);
lean_dec_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__2(v_value_3279_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3280_ = _res.v0;
v___y_3281_ = _res.v1;
}
if (v___y_3281_ == 0)
{
lean_object* v_timeout_3282_; uint8_t v_trimProofs_3283_; uint8_t v_binaryProofs_3284_; uint8_t v_acNf_3285_; uint8_t v_andFlattening_3286_; uint8_t v_embeddedConstraintSubst_3287_; uint8_t v_structures_3288_; uint8_t v_fixedInt_3289_; uint8_t v_enums_3290_; uint8_t v_graphviz_3291_; lean_object* v_maxSteps_3292_; uint8_t v_shortCircuit_3293_; uint8_t v_solverMode_3294_; uint8_t v_uf_3295_; lean_object* v_cegarRounds_3296_; uint8_t v_epr_3297_; uint8_t v_eprProjections_3298_; uint8_t v_eprRepairStratification_3299_; lean_object* v___x_3301_; uint8_t v_isShared_3302_; uint8_t v_isSharedCheck_3308_; 
v_timeout_3282_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3283_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3284_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3285_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3286_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3287_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3288_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3289_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3290_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3291_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3292_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3293_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3294_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3295_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3296_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3297_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprProjections_3298_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3299_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3308_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3308_ == 0)
{
v___x_3301_ = v_config_2904_;
v_isShared_3302_ = v_isSharedCheck_3308_;
goto v_resetjp_3300_;
}
else
{
lean_inc(v_cegarRounds_3296_);
lean_inc(v_maxSteps_3292_);
lean_inc(v_timeout_3282_);
lean_dec(v_config_2904_);
v___x_3301_ = lean_box(0);
v_isShared_3302_ = v_isSharedCheck_3308_;
goto v_resetjp_3300_;
}
v_resetjp_3300_:
{
lean_object* v___x_3304_; 
if (v_isShared_3302_ == 0)
{
v___x_3304_ = v___x_3301_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v_timeout_3282_);
lean_ctor_set(v_reuseFailAlloc_3307_, 1, v_maxSteps_3292_);
lean_ctor_set(v_reuseFailAlloc_3307_, 2, v_cegarRounds_3296_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3, v_trimProofs_3283_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 1, v_binaryProofs_3284_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 2, v_acNf_3285_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 3, v_andFlattening_3286_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3287_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 5, v_structures_3288_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 6, v_fixedInt_3289_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 7, v_enums_3290_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 8, v_graphviz_3291_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 9, v_shortCircuit_3293_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 10, v_solverMode_3294_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 11, v_uf_3295_);
lean_ctor_set_uint8(v_reuseFailAlloc_3307_, sizeof(void*)*3 + 12, v_epr_3297_);
v___x_3304_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
uint8_t v___x_3305_; uint8_t v_tag_3306_; 
v___x_3305_ = lean_unbox(v___y_3280_);
lean_dec(v___y_3280_);
lean_ctor_set_uint8(v___x_3304_, sizeof(void*)*3 + 13, v___x_3305_);
lean_ctor_set_uint8(v___x_3304_, sizeof(void*)*3 + 14, v_eprProjections_3298_);
lean_ctor_set_uint8(v___x_3304_, sizeof(void*)*3 + 15, v_eprRepairStratification_3299_);
v_tag_3306_ = 0;
struct lean_results_1 _res = {v___x_3304_, v_tag_3306_};
return _res;
}
}
}
else
{
uint8_t v_tag_3309_; 
lean_dec_ref(v_config_2904_);
v_tag_3309_ = 1;
struct lean_results_1 _res = {v___y_3280_, v_tag_3309_};
return _res;
}
}
else
{
uint8_t v_tag_3310_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3310_ = 1;
struct lean_results_1 _res = {v___y_3277_, v_tag_3310_};
return _res;
}
}
}
else
{
uint8_t v_tag_3311_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3311_ = 1;
struct lean_results_1 _res = {v___y_3274_, v_tag_3311_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3312_; uint8_t v___x_3313_; 
v___x_3312_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__20));
v___x_3313_ = lean_string_dec_lt(v___x_2922_, v___x_3312_);
if (v___x_3313_ == 0)
{
uint8_t v___x_3314_; 
v___x_3314_ = lean_string_dec_eq(v___x_2922_, v___x_3312_);
if (v___x_3314_ == 0)
{
lean_object* v___x_3315_; uint8_t v___x_3316_; 
v___x_3315_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__21));
v___x_3316_ = lean_string_dec_eq(v___x_2922_, v___x_3315_);
if (v___x_3316_ == 0)
{
lean_object* v___x_3317_; uint8_t v___x_3318_; 
v___x_3317_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2_));
v___x_3318_ = lean_string_dec_eq(v___x_2922_, v___x_3317_);
if (v___x_3318_ == 0)
{
lean_object* v___x_3319_; uint8_t v___x_3320_; 
v___x_3319_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__22));
v___x_3320_ = lean_string_dec_eq(v___x_2922_, v___x_3319_);
if (v___x_3320_ == 0)
{
lean_object* v___x_3321_; uint8_t v___x_3322_; 
v___x_3321_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__23));
v___x_3322_ = lean_string_dec_eq(v___x_2922_, v___x_3321_);
lean_dec_ref(v___x_2922_);
if (v___x_3322_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_3323_; lean_object* v___y_3324_; uint8_t v___y_3325_; 
v___x_3323_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__24));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3323_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3324_ = _res.v0;
v___y_3325_ = _res.v1;
}
if (v___y_3325_ == 0)
{
uint8_t v___x_3326_; 
lean_dec(v___y_3324_);
v___x_3326_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3326_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3327_; uint8_t v___y_3328_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3327_ = _res.v0;
v___y_3328_ = _res.v1;
}
if (v___y_3328_ == 0)
{
lean_object* v_timeout_3329_; uint8_t v_trimProofs_3330_; uint8_t v_binaryProofs_3331_; uint8_t v_acNf_3332_; uint8_t v_andFlattening_3333_; uint8_t v_embeddedConstraintSubst_3334_; uint8_t v_structures_3335_; uint8_t v_fixedInt_3336_; uint8_t v_enums_3337_; uint8_t v_graphviz_3338_; lean_object* v_maxSteps_3339_; uint8_t v_shortCircuit_3340_; uint8_t v_solverMode_3341_; uint8_t v_uf_3342_; lean_object* v_cegarRounds_3343_; uint8_t v_epr_3344_; uint8_t v_eprSymBreak_3345_; uint8_t v_eprProjections_3346_; lean_object* v___x_3348_; uint8_t v_isShared_3349_; uint8_t v_isSharedCheck_3355_; 
v_timeout_3329_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3330_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3331_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3332_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3333_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3334_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3335_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3336_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3337_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3338_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3339_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3340_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3341_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3342_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3343_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3344_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3345_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3346_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_isSharedCheck_3355_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3355_ == 0)
{
v___x_3348_ = v_config_2904_;
v_isShared_3349_ = v_isSharedCheck_3355_;
goto v_resetjp_3347_;
}
else
{
lean_inc(v_cegarRounds_3343_);
lean_inc(v_maxSteps_3339_);
lean_inc(v_timeout_3329_);
lean_dec(v_config_2904_);
v___x_3348_ = lean_box(0);
v_isShared_3349_ = v_isSharedCheck_3355_;
goto v_resetjp_3347_;
}
v_resetjp_3347_:
{
lean_object* v___x_3351_; 
if (v_isShared_3349_ == 0)
{
v___x_3351_ = v___x_3348_;
goto v_reusejp_3350_;
}
else
{
lean_object* v_reuseFailAlloc_3354_; 
v_reuseFailAlloc_3354_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3354_, 0, v_timeout_3329_);
lean_ctor_set(v_reuseFailAlloc_3354_, 1, v_maxSteps_3339_);
lean_ctor_set(v_reuseFailAlloc_3354_, 2, v_cegarRounds_3343_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3, v_trimProofs_3330_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 1, v_binaryProofs_3331_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 2, v_acNf_3332_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 3, v_andFlattening_3333_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3334_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 5, v_structures_3335_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 6, v_fixedInt_3336_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 7, v_enums_3337_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 8, v_graphviz_3338_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 9, v_shortCircuit_3340_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 10, v_solverMode_3341_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 11, v_uf_3342_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 12, v_epr_3344_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 13, v_eprSymBreak_3345_);
lean_ctor_set_uint8(v_reuseFailAlloc_3354_, sizeof(void*)*3 + 14, v_eprProjections_3346_);
v___x_3351_ = v_reuseFailAlloc_3354_;
goto v_reusejp_3350_;
}
v_reusejp_3350_:
{
uint8_t v___x_3352_; uint8_t v_tag_3353_; 
v___x_3352_ = lean_unbox(v___y_3327_);
lean_dec(v___y_3327_);
lean_ctor_set_uint8(v___x_3351_, sizeof(void*)*3 + 15, v___x_3352_);
v_tag_3353_ = 0;
struct lean_results_1 _res = {v___x_3351_, v_tag_3353_};
return _res;
}
}
}
else
{
uint8_t v_tag_3356_; 
lean_dec_ref(v_config_2904_);
v_tag_3356_ = 1;
struct lean_results_1 _res = {v___y_3327_, v_tag_3356_};
return _res;
}
}
}
else
{
uint8_t v_tag_3357_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3357_ = 1;
struct lean_results_1 _res = {v___y_3324_, v_tag_3357_};
return _res;
}
}
}
else
{
lean_object* v___x_3358_; lean_object* v___y_3359_; uint8_t v___y_3360_; 
lean_dec_ref(v___x_2922_);
v___x_3358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__25));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3358_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3359_ = _res.v0;
v___y_3360_ = _res.v1;
}
if (v___y_3360_ == 0)
{
uint8_t v___x_3361_; 
lean_dec(v___y_3359_);
v___x_3361_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3361_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3362_; uint8_t v___y_3363_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3362_ = _res.v0;
v___y_3363_ = _res.v1;
}
if (v___y_3363_ == 0)
{
lean_object* v_timeout_3364_; uint8_t v_trimProofs_3365_; uint8_t v_binaryProofs_3366_; uint8_t v_acNf_3367_; uint8_t v_andFlattening_3368_; uint8_t v_embeddedConstraintSubst_3369_; uint8_t v_structures_3370_; uint8_t v_fixedInt_3371_; uint8_t v_enums_3372_; uint8_t v_graphviz_3373_; lean_object* v_maxSteps_3374_; uint8_t v_shortCircuit_3375_; uint8_t v_solverMode_3376_; uint8_t v_uf_3377_; lean_object* v_cegarRounds_3378_; uint8_t v_epr_3379_; uint8_t v_eprSymBreak_3380_; uint8_t v_eprRepairStratification_3381_; lean_object* v___x_3383_; uint8_t v_isShared_3384_; uint8_t v_isSharedCheck_3390_; 
v_timeout_3364_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3365_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3366_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3367_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3368_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3369_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3370_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3371_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3372_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3373_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3374_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3375_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3376_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3377_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3378_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3379_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3380_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprRepairStratification_3381_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3390_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3390_ == 0)
{
v___x_3383_ = v_config_2904_;
v_isShared_3384_ = v_isSharedCheck_3390_;
goto v_resetjp_3382_;
}
else
{
lean_inc(v_cegarRounds_3378_);
lean_inc(v_maxSteps_3374_);
lean_inc(v_timeout_3364_);
lean_dec(v_config_2904_);
v___x_3383_ = lean_box(0);
v_isShared_3384_ = v_isSharedCheck_3390_;
goto v_resetjp_3382_;
}
v_resetjp_3382_:
{
lean_object* v___x_3386_; 
if (v_isShared_3384_ == 0)
{
v___x_3386_ = v___x_3383_;
goto v_reusejp_3385_;
}
else
{
lean_object* v_reuseFailAlloc_3389_; 
v_reuseFailAlloc_3389_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3389_, 0, v_timeout_3364_);
lean_ctor_set(v_reuseFailAlloc_3389_, 1, v_maxSteps_3374_);
lean_ctor_set(v_reuseFailAlloc_3389_, 2, v_cegarRounds_3378_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3, v_trimProofs_3365_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 1, v_binaryProofs_3366_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 2, v_acNf_3367_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 3, v_andFlattening_3368_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3369_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 5, v_structures_3370_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 6, v_fixedInt_3371_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 7, v_enums_3372_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 8, v_graphviz_3373_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 9, v_shortCircuit_3375_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 10, v_solverMode_3376_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 11, v_uf_3377_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 12, v_epr_3379_);
lean_ctor_set_uint8(v_reuseFailAlloc_3389_, sizeof(void*)*3 + 13, v_eprSymBreak_3380_);
v___x_3386_ = v_reuseFailAlloc_3389_;
goto v_reusejp_3385_;
}
v_reusejp_3385_:
{
uint8_t v___x_3387_; uint8_t v_tag_3388_; 
v___x_3387_ = lean_unbox(v___y_3362_);
lean_dec(v___y_3362_);
lean_ctor_set_uint8(v___x_3386_, sizeof(void*)*3 + 14, v___x_3387_);
lean_ctor_set_uint8(v___x_3386_, sizeof(void*)*3 + 15, v_eprRepairStratification_3381_);
v_tag_3388_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3388_};
return _res;
}
}
}
else
{
uint8_t v_tag_3391_; 
lean_dec_ref(v_config_2904_);
v_tag_3391_ = 1;
struct lean_results_1 _res = {v___y_3362_, v_tag_3391_};
return _res;
}
}
}
else
{
uint8_t v_tag_3392_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3392_ = 1;
struct lean_results_1 _res = {v___y_3359_, v_tag_3392_};
return _res;
}
}
}
else
{
lean_object* v___x_3393_; lean_object* v___y_3394_; uint8_t v___y_3395_; 
lean_dec_ref(v___x_2922_);
v___x_3393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__26));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3393_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3394_ = _res.v0;
v___y_3395_ = _res.v1;
}
if (v___y_3395_ == 0)
{
uint8_t v___x_3396_; 
lean_dec(v___y_3394_);
v___x_3396_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3396_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3397_; uint8_t v___y_3398_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3397_ = _res.v0;
v___y_3398_ = _res.v1;
}
if (v___y_3398_ == 0)
{
lean_object* v_timeout_3399_; uint8_t v_trimProofs_3400_; uint8_t v_binaryProofs_3401_; uint8_t v_acNf_3402_; uint8_t v_andFlattening_3403_; uint8_t v_embeddedConstraintSubst_3404_; uint8_t v_structures_3405_; uint8_t v_fixedInt_3406_; uint8_t v_enums_3407_; uint8_t v_graphviz_3408_; lean_object* v_maxSteps_3409_; uint8_t v_shortCircuit_3410_; uint8_t v_solverMode_3411_; uint8_t v_uf_3412_; lean_object* v_cegarRounds_3413_; uint8_t v_eprSymBreak_3414_; uint8_t v_eprProjections_3415_; uint8_t v_eprRepairStratification_3416_; lean_object* v___x_3418_; uint8_t v_isShared_3419_; uint8_t v_isSharedCheck_3425_; 
v_timeout_3399_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3400_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3401_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3402_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3403_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3404_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3405_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3406_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3407_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3408_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3409_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3410_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3411_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3412_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3413_ = lean_ctor_get(v_config_2904_, 2);
v_eprSymBreak_3414_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3415_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3416_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3425_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3425_ == 0)
{
v___x_3418_ = v_config_2904_;
v_isShared_3419_ = v_isSharedCheck_3425_;
goto v_resetjp_3417_;
}
else
{
lean_inc(v_cegarRounds_3413_);
lean_inc(v_maxSteps_3409_);
lean_inc(v_timeout_3399_);
lean_dec(v_config_2904_);
v___x_3418_ = lean_box(0);
v_isShared_3419_ = v_isSharedCheck_3425_;
goto v_resetjp_3417_;
}
v_resetjp_3417_:
{
lean_object* v___x_3421_; 
if (v_isShared_3419_ == 0)
{
v___x_3421_ = v___x_3418_;
goto v_reusejp_3420_;
}
else
{
lean_object* v_reuseFailAlloc_3424_; 
v_reuseFailAlloc_3424_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3424_, 0, v_timeout_3399_);
lean_ctor_set(v_reuseFailAlloc_3424_, 1, v_maxSteps_3409_);
lean_ctor_set(v_reuseFailAlloc_3424_, 2, v_cegarRounds_3413_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3, v_trimProofs_3400_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 1, v_binaryProofs_3401_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 2, v_acNf_3402_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 3, v_andFlattening_3403_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3404_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 5, v_structures_3405_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 6, v_fixedInt_3406_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 7, v_enums_3407_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 8, v_graphviz_3408_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 9, v_shortCircuit_3410_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 10, v_solverMode_3411_);
lean_ctor_set_uint8(v_reuseFailAlloc_3424_, sizeof(void*)*3 + 11, v_uf_3412_);
v___x_3421_ = v_reuseFailAlloc_3424_;
goto v_reusejp_3420_;
}
v_reusejp_3420_:
{
uint8_t v___x_3422_; uint8_t v_tag_3423_; 
v___x_3422_ = lean_unbox(v___y_3397_);
lean_dec(v___y_3397_);
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*3 + 12, v___x_3422_);
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*3 + 13, v_eprSymBreak_3414_);
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*3 + 14, v_eprProjections_3415_);
lean_ctor_set_uint8(v___x_3421_, sizeof(void*)*3 + 15, v_eprRepairStratification_3416_);
v_tag_3423_ = 0;
struct lean_results_1 _res = {v___x_3421_, v_tag_3423_};
return _res;
}
}
}
else
{
uint8_t v_tag_3426_; 
lean_dec_ref(v_config_2904_);
v_tag_3426_ = 1;
struct lean_results_1 _res = {v___y_3397_, v_tag_3426_};
return _res;
}
}
}
else
{
uint8_t v_tag_3427_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3427_ = 1;
struct lean_results_1 _res = {v___y_3394_, v_tag_3427_};
return _res;
}
}
}
else
{
lean_object* v___x_3428_; lean_object* v___y_3429_; uint8_t v___y_3430_; 
lean_dec_ref(v___x_2922_);
v___x_3428_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__27));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3428_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3429_ = _res.v0;
v___y_3430_ = _res.v1;
}
if (v___y_3430_ == 0)
{
uint8_t v___x_3431_; 
lean_dec(v___y_3429_);
v___x_3431_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3431_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3432_; uint8_t v___y_3433_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3432_ = _res.v0;
v___y_3433_ = _res.v1;
}
if (v___y_3433_ == 0)
{
lean_object* v_timeout_3434_; uint8_t v_trimProofs_3435_; uint8_t v_binaryProofs_3436_; uint8_t v_acNf_3437_; uint8_t v_andFlattening_3438_; uint8_t v_embeddedConstraintSubst_3439_; uint8_t v_structures_3440_; uint8_t v_fixedInt_3441_; uint8_t v_graphviz_3442_; lean_object* v_maxSteps_3443_; uint8_t v_shortCircuit_3444_; uint8_t v_solverMode_3445_; uint8_t v_uf_3446_; lean_object* v_cegarRounds_3447_; uint8_t v_epr_3448_; uint8_t v_eprSymBreak_3449_; uint8_t v_eprProjections_3450_; uint8_t v_eprRepairStratification_3451_; lean_object* v___x_3453_; uint8_t v_isShared_3454_; uint8_t v_isSharedCheck_3460_; 
v_timeout_3434_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3435_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3436_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3437_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3438_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3439_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3440_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3441_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_graphviz_3442_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3443_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3444_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3445_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3446_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3447_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3448_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3449_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3450_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3451_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3460_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3460_ == 0)
{
v___x_3453_ = v_config_2904_;
v_isShared_3454_ = v_isSharedCheck_3460_;
goto v_resetjp_3452_;
}
else
{
lean_inc(v_cegarRounds_3447_);
lean_inc(v_maxSteps_3443_);
lean_inc(v_timeout_3434_);
lean_dec(v_config_2904_);
v___x_3453_ = lean_box(0);
v_isShared_3454_ = v_isSharedCheck_3460_;
goto v_resetjp_3452_;
}
v_resetjp_3452_:
{
lean_object* v___x_3456_; 
if (v_isShared_3454_ == 0)
{
v___x_3456_ = v___x_3453_;
goto v_reusejp_3455_;
}
else
{
lean_object* v_reuseFailAlloc_3459_; 
v_reuseFailAlloc_3459_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3459_, 0, v_timeout_3434_);
lean_ctor_set(v_reuseFailAlloc_3459_, 1, v_maxSteps_3443_);
lean_ctor_set(v_reuseFailAlloc_3459_, 2, v_cegarRounds_3447_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3, v_trimProofs_3435_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 1, v_binaryProofs_3436_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 2, v_acNf_3437_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 3, v_andFlattening_3438_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3439_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 5, v_structures_3440_);
lean_ctor_set_uint8(v_reuseFailAlloc_3459_, sizeof(void*)*3 + 6, v_fixedInt_3441_);
v___x_3456_ = v_reuseFailAlloc_3459_;
goto v_reusejp_3455_;
}
v_reusejp_3455_:
{
uint8_t v___x_3457_; uint8_t v_tag_3458_; 
v___x_3457_ = lean_unbox(v___y_3432_);
lean_dec(v___y_3432_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 7, v___x_3457_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 8, v_graphviz_3442_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 9, v_shortCircuit_3444_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 10, v_solverMode_3445_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 11, v_uf_3446_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 12, v_epr_3448_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 13, v_eprSymBreak_3449_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 14, v_eprProjections_3450_);
lean_ctor_set_uint8(v___x_3456_, sizeof(void*)*3 + 15, v_eprRepairStratification_3451_);
v_tag_3458_ = 0;
struct lean_results_1 _res = {v___x_3456_, v_tag_3458_};
return _res;
}
}
}
else
{
uint8_t v_tag_3461_; 
lean_dec_ref(v_config_2904_);
v_tag_3461_ = 1;
struct lean_results_1 _res = {v___y_3432_, v_tag_3461_};
return _res;
}
}
}
else
{
uint8_t v_tag_3462_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3462_ = 1;
struct lean_results_1 _res = {v___y_3429_, v_tag_3462_};
return _res;
}
}
}
else
{
lean_object* v___x_3463_; lean_object* v___y_3464_; uint8_t v___y_3465_; 
lean_dec_ref(v___x_2922_);
v___x_3463_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__28));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3463_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3464_ = _res.v0;
v___y_3465_ = _res.v1;
}
if (v___y_3465_ == 0)
{
uint8_t v___x_3466_; 
lean_dec(v___y_3464_);
v___x_3466_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3466_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3467_; uint8_t v___y_3468_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3467_ = _res.v0;
v___y_3468_ = _res.v1;
}
if (v___y_3468_ == 0)
{
lean_object* v_timeout_3469_; uint8_t v_trimProofs_3470_; uint8_t v_binaryProofs_3471_; uint8_t v_acNf_3472_; uint8_t v_andFlattening_3473_; uint8_t v_structures_3474_; uint8_t v_fixedInt_3475_; uint8_t v_enums_3476_; uint8_t v_graphviz_3477_; lean_object* v_maxSteps_3478_; uint8_t v_shortCircuit_3479_; uint8_t v_solverMode_3480_; uint8_t v_uf_3481_; lean_object* v_cegarRounds_3482_; uint8_t v_epr_3483_; uint8_t v_eprSymBreak_3484_; uint8_t v_eprProjections_3485_; uint8_t v_eprRepairStratification_3486_; lean_object* v___x_3488_; uint8_t v_isShared_3489_; uint8_t v_isSharedCheck_3495_; 
v_timeout_3469_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3470_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3471_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3472_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3473_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_structures_3474_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3475_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3476_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3477_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3478_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3479_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3480_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3481_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3482_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3483_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3484_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3485_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3486_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3495_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3495_ == 0)
{
v___x_3488_ = v_config_2904_;
v_isShared_3489_ = v_isSharedCheck_3495_;
goto v_resetjp_3487_;
}
else
{
lean_inc(v_cegarRounds_3482_);
lean_inc(v_maxSteps_3478_);
lean_inc(v_timeout_3469_);
lean_dec(v_config_2904_);
v___x_3488_ = lean_box(0);
v_isShared_3489_ = v_isSharedCheck_3495_;
goto v_resetjp_3487_;
}
v_resetjp_3487_:
{
lean_object* v___x_3491_; 
if (v_isShared_3489_ == 0)
{
v___x_3491_ = v___x_3488_;
goto v_reusejp_3490_;
}
else
{
lean_object* v_reuseFailAlloc_3494_; 
v_reuseFailAlloc_3494_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3494_, 0, v_timeout_3469_);
lean_ctor_set(v_reuseFailAlloc_3494_, 1, v_maxSteps_3478_);
lean_ctor_set(v_reuseFailAlloc_3494_, 2, v_cegarRounds_3482_);
lean_ctor_set_uint8(v_reuseFailAlloc_3494_, sizeof(void*)*3, v_trimProofs_3470_);
lean_ctor_set_uint8(v_reuseFailAlloc_3494_, sizeof(void*)*3 + 1, v_binaryProofs_3471_);
lean_ctor_set_uint8(v_reuseFailAlloc_3494_, sizeof(void*)*3 + 2, v_acNf_3472_);
lean_ctor_set_uint8(v_reuseFailAlloc_3494_, sizeof(void*)*3 + 3, v_andFlattening_3473_);
v___x_3491_ = v_reuseFailAlloc_3494_;
goto v_reusejp_3490_;
}
v_reusejp_3490_:
{
uint8_t v___x_3492_; uint8_t v_tag_3493_; 
v___x_3492_ = lean_unbox(v___y_3467_);
lean_dec(v___y_3467_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 4, v___x_3492_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 5, v_structures_3474_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 6, v_fixedInt_3475_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 7, v_enums_3476_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 8, v_graphviz_3477_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 9, v_shortCircuit_3479_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 10, v_solverMode_3480_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 11, v_uf_3481_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 12, v_epr_3483_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 13, v_eprSymBreak_3484_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 14, v_eprProjections_3485_);
lean_ctor_set_uint8(v___x_3491_, sizeof(void*)*3 + 15, v_eprRepairStratification_3486_);
v_tag_3493_ = 0;
struct lean_results_1 _res = {v___x_3491_, v_tag_3493_};
return _res;
}
}
}
else
{
uint8_t v_tag_3496_; 
lean_dec_ref(v_config_2904_);
v_tag_3496_ = 1;
struct lean_results_1 _res = {v___y_3467_, v_tag_3496_};
return _res;
}
}
}
else
{
uint8_t v_tag_3497_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3497_ = 1;
struct lean_results_1 _res = {v___y_3464_, v_tag_3497_};
return _res;
}
}
}
else
{
lean_object* v___x_3498_; uint8_t v___x_3499_; 
v___x_3498_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__29));
v___x_3499_ = lean_string_dec_eq(v___x_2922_, v___x_3498_);
if (v___x_3499_ == 0)
{
lean_object* v___x_3500_; uint8_t v___x_3501_; 
v___x_3500_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__30));
v___x_3501_ = lean_string_dec_eq(v___x_2922_, v___x_3500_);
if (v___x_3501_ == 0)
{
lean_object* v___x_3502_; uint8_t v___x_3503_; 
v___x_3502_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__31));
v___x_3503_ = lean_string_dec_eq(v___x_2922_, v___x_3502_);
if (v___x_3503_ == 0)
{
lean_object* v___x_3504_; uint8_t v___x_3505_; 
v___x_3504_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__32));
v___x_3505_ = lean_string_dec_eq(v___x_2922_, v___x_3504_);
if (v___x_3505_ == 0)
{
lean_object* v___x_3506_; uint8_t v___x_3507_; 
lean_dec_ref(v_config_2904_);
v___x_3506_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__33));
v___x_3507_ = lean_string_dec_eq(v___x_2922_, v___x_3506_);
lean_dec_ref(v___x_2922_);
if (v___x_3507_ == 0)
{
lean_dec_ref(v_item_2905_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
uint8_t v___x_3508_; 
v___x_3508_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3508_ == 0)
{
lean_dec_ref(v_item_2905_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v_value_3509_; 
lean_dec_ref(v___x_2923_);
v_value_3509_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3509_);
lean_dec_ref(v_item_2905_);
return l_Lean_Elab_ConfigEval_evalExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem_spec__0(v_value_3509_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
}
}
}
else
{
lean_object* v___x_3512_; lean_object* v___y_3513_; uint8_t v___y_3514_; 
lean_dec_ref(v___x_2922_);
v___x_3512_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__34));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3512_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3513_ = _res.v0;
v___y_3514_ = _res.v1;
}
if (v___y_3514_ == 0)
{
uint8_t v___x_3515_; 
lean_dec(v___y_3513_);
v___x_3515_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3515_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3516_; uint8_t v___y_3517_; 
lean_dec_ref(v___x_2923_);
lean_inc_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_checkNotBool(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3516_ = _res.v0;
v___y_3517_ = _res.v1;
}
if (v___y_3517_ == 0)
{
lean_object* v_value_3518_; lean_object* v___y_3519_; uint8_t v___y_3520_; 
lean_dec(v___y_3516_);
v_value_3518_ = lean_ctor_get(v_item_2905_, 2);
lean_inc(v_value_3518_);
lean_dec_ref(v_item_2905_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__0(v_value_3518_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3519_ = _res.v0;
v___y_3520_ = _res.v1;
}
if (v___y_3520_ == 0)
{
lean_object* v_timeout_3521_; uint8_t v_trimProofs_3522_; uint8_t v_binaryProofs_3523_; uint8_t v_acNf_3524_; uint8_t v_andFlattening_3525_; uint8_t v_embeddedConstraintSubst_3526_; uint8_t v_structures_3527_; uint8_t v_fixedInt_3528_; uint8_t v_enums_3529_; uint8_t v_graphviz_3530_; lean_object* v_maxSteps_3531_; uint8_t v_shortCircuit_3532_; uint8_t v_solverMode_3533_; uint8_t v_uf_3534_; uint8_t v_epr_3535_; uint8_t v_eprSymBreak_3536_; uint8_t v_eprProjections_3537_; uint8_t v_eprRepairStratification_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3546_; 
v_timeout_3521_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3522_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3523_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3524_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3525_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3526_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3527_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3528_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3529_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3530_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3531_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3532_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3533_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3534_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_epr_3535_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3536_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3537_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3538_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3546_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3546_ == 0)
{
lean_object* v_unused_3547_; 
v_unused_3547_ = lean_ctor_get(v_config_2904_, 2);
lean_dec(v_unused_3547_);
v___x_3540_ = v_config_2904_;
v_isShared_3541_ = v_isSharedCheck_3546_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_maxSteps_3531_);
lean_inc(v_timeout_3521_);
lean_dec(v_config_2904_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3546_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
lean_object* v___x_3543_; 
if (v_isShared_3541_ == 0)
{
lean_ctor_set(v___x_3540_, 2, v___y_3519_);
v___x_3543_ = v___x_3540_;
goto v_reusejp_3542_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v_timeout_3521_);
lean_ctor_set(v_reuseFailAlloc_3545_, 1, v_maxSteps_3531_);
lean_ctor_set(v_reuseFailAlloc_3545_, 2, v___y_3519_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3, v_trimProofs_3522_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 1, v_binaryProofs_3523_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 2, v_acNf_3524_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 3, v_andFlattening_3525_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3526_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 5, v_structures_3527_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 6, v_fixedInt_3528_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 7, v_enums_3529_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 8, v_graphviz_3530_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 9, v_shortCircuit_3532_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 10, v_solverMode_3533_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 11, v_uf_3534_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 12, v_epr_3535_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 13, v_eprSymBreak_3536_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 14, v_eprProjections_3537_);
lean_ctor_set_uint8(v_reuseFailAlloc_3545_, sizeof(void*)*3 + 15, v_eprRepairStratification_3538_);
v___x_3543_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3542_;
}
v_reusejp_3542_:
{
uint8_t v_tag_3544_; 
v_tag_3544_ = 0;
struct lean_results_1 _res = {v___x_3543_, v_tag_3544_};
return _res;
}
}
}
else
{
uint8_t v_tag_3548_; 
lean_dec_ref(v_config_2904_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3519_, v_tag_3548_};
return _res;
}
}
else
{
uint8_t v_tag_3549_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3549_ = 1;
struct lean_results_1 _res = {v___y_3516_, v_tag_3549_};
return _res;
}
}
}
else
{
uint8_t v_tag_3550_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3550_ = 1;
struct lean_results_1 _res = {v___y_3513_, v_tag_3550_};
return _res;
}
}
}
else
{
lean_object* v___x_3551_; lean_object* v___y_3552_; uint8_t v___y_3553_; 
lean_dec_ref(v___x_2922_);
v___x_3551_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__35));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3551_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3552_ = _res.v0;
v___y_3553_ = _res.v1;
}
if (v___y_3553_ == 0)
{
uint8_t v___x_3554_; 
lean_dec(v___y_3552_);
v___x_3554_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3554_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3555_; uint8_t v___y_3556_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3555_ = _res.v0;
v___y_3556_ = _res.v1;
}
if (v___y_3556_ == 0)
{
lean_object* v_timeout_3557_; uint8_t v_trimProofs_3558_; uint8_t v_acNf_3559_; uint8_t v_andFlattening_3560_; uint8_t v_embeddedConstraintSubst_3561_; uint8_t v_structures_3562_; uint8_t v_fixedInt_3563_; uint8_t v_enums_3564_; uint8_t v_graphviz_3565_; lean_object* v_maxSteps_3566_; uint8_t v_shortCircuit_3567_; uint8_t v_solverMode_3568_; uint8_t v_uf_3569_; lean_object* v_cegarRounds_3570_; uint8_t v_epr_3571_; uint8_t v_eprSymBreak_3572_; uint8_t v_eprProjections_3573_; uint8_t v_eprRepairStratification_3574_; lean_object* v___x_3576_; uint8_t v_isShared_3577_; uint8_t v_isSharedCheck_3583_; 
v_timeout_3557_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3558_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_acNf_3559_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_andFlattening_3560_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3561_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3562_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3563_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3564_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3565_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3566_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3567_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3568_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3569_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3570_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3571_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3572_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3573_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3574_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3583_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3583_ == 0)
{
v___x_3576_ = v_config_2904_;
v_isShared_3577_ = v_isSharedCheck_3583_;
goto v_resetjp_3575_;
}
else
{
lean_inc(v_cegarRounds_3570_);
lean_inc(v_maxSteps_3566_);
lean_inc(v_timeout_3557_);
lean_dec(v_config_2904_);
v___x_3576_ = lean_box(0);
v_isShared_3577_ = v_isSharedCheck_3583_;
goto v_resetjp_3575_;
}
v_resetjp_3575_:
{
lean_object* v___x_3579_; 
if (v_isShared_3577_ == 0)
{
v___x_3579_ = v___x_3576_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3582_; 
v_reuseFailAlloc_3582_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3582_, 0, v_timeout_3557_);
lean_ctor_set(v_reuseFailAlloc_3582_, 1, v_maxSteps_3566_);
lean_ctor_set(v_reuseFailAlloc_3582_, 2, v_cegarRounds_3570_);
lean_ctor_set_uint8(v_reuseFailAlloc_3582_, sizeof(void*)*3, v_trimProofs_3558_);
v___x_3579_ = v_reuseFailAlloc_3582_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
uint8_t v___x_3580_; uint8_t v_tag_3581_; 
v___x_3580_ = lean_unbox(v___y_3555_);
lean_dec(v___y_3555_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 1, v___x_3580_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 2, v_acNf_3559_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 3, v_andFlattening_3560_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3561_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 5, v_structures_3562_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 6, v_fixedInt_3563_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 7, v_enums_3564_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 8, v_graphviz_3565_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 9, v_shortCircuit_3567_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 10, v_solverMode_3568_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 11, v_uf_3569_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 12, v_epr_3571_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 13, v_eprSymBreak_3572_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 14, v_eprProjections_3573_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*3 + 15, v_eprRepairStratification_3574_);
v_tag_3581_ = 0;
struct lean_results_1 _res = {v___x_3579_, v_tag_3581_};
return _res;
}
}
}
else
{
uint8_t v_tag_3584_; 
lean_dec_ref(v_config_2904_);
v_tag_3584_ = 1;
struct lean_results_1 _res = {v___y_3555_, v_tag_3584_};
return _res;
}
}
}
else
{
uint8_t v_tag_3585_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3585_ = 1;
struct lean_results_1 _res = {v___y_3552_, v_tag_3585_};
return _res;
}
}
}
else
{
lean_object* v___x_3586_; lean_object* v___y_3587_; uint8_t v___y_3588_; 
lean_dec_ref(v___x_2922_);
v___x_3586_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__36));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3586_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3587_ = _res.v0;
v___y_3588_ = _res.v1;
}
if (v___y_3588_ == 0)
{
uint8_t v___x_3589_; 
lean_dec(v___y_3587_);
v___x_3589_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3589_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3590_; uint8_t v___y_3591_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3590_ = _res.v0;
v___y_3591_ = _res.v1;
}
if (v___y_3591_ == 0)
{
lean_object* v_timeout_3592_; uint8_t v_trimProofs_3593_; uint8_t v_binaryProofs_3594_; uint8_t v_acNf_3595_; uint8_t v_embeddedConstraintSubst_3596_; uint8_t v_structures_3597_; uint8_t v_fixedInt_3598_; uint8_t v_enums_3599_; uint8_t v_graphviz_3600_; lean_object* v_maxSteps_3601_; uint8_t v_shortCircuit_3602_; uint8_t v_solverMode_3603_; uint8_t v_uf_3604_; lean_object* v_cegarRounds_3605_; uint8_t v_epr_3606_; uint8_t v_eprSymBreak_3607_; uint8_t v_eprProjections_3608_; uint8_t v_eprRepairStratification_3609_; lean_object* v___x_3611_; uint8_t v_isShared_3612_; uint8_t v_isSharedCheck_3618_; 
v_timeout_3592_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3593_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3594_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_acNf_3595_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 2);
v_embeddedConstraintSubst_3596_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3597_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3598_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3599_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3600_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3601_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3602_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3603_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3604_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3605_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3606_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3607_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3608_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3609_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3618_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3618_ == 0)
{
v___x_3611_ = v_config_2904_;
v_isShared_3612_ = v_isSharedCheck_3618_;
goto v_resetjp_3610_;
}
else
{
lean_inc(v_cegarRounds_3605_);
lean_inc(v_maxSteps_3601_);
lean_inc(v_timeout_3592_);
lean_dec(v_config_2904_);
v___x_3611_ = lean_box(0);
v_isShared_3612_ = v_isSharedCheck_3618_;
goto v_resetjp_3610_;
}
v_resetjp_3610_:
{
lean_object* v___x_3614_; 
if (v_isShared_3612_ == 0)
{
v___x_3614_ = v___x_3611_;
goto v_reusejp_3613_;
}
else
{
lean_object* v_reuseFailAlloc_3617_; 
v_reuseFailAlloc_3617_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3617_, 0, v_timeout_3592_);
lean_ctor_set(v_reuseFailAlloc_3617_, 1, v_maxSteps_3601_);
lean_ctor_set(v_reuseFailAlloc_3617_, 2, v_cegarRounds_3605_);
lean_ctor_set_uint8(v_reuseFailAlloc_3617_, sizeof(void*)*3, v_trimProofs_3593_);
lean_ctor_set_uint8(v_reuseFailAlloc_3617_, sizeof(void*)*3 + 1, v_binaryProofs_3594_);
lean_ctor_set_uint8(v_reuseFailAlloc_3617_, sizeof(void*)*3 + 2, v_acNf_3595_);
v___x_3614_ = v_reuseFailAlloc_3617_;
goto v_reusejp_3613_;
}
v_reusejp_3613_:
{
uint8_t v___x_3615_; uint8_t v_tag_3616_; 
v___x_3615_ = lean_unbox(v___y_3590_);
lean_dec(v___y_3590_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 3, v___x_3615_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3596_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 5, v_structures_3597_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 6, v_fixedInt_3598_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 7, v_enums_3599_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 8, v_graphviz_3600_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 9, v_shortCircuit_3602_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 10, v_solverMode_3603_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 11, v_uf_3604_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 12, v_epr_3606_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 13, v_eprSymBreak_3607_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 14, v_eprProjections_3608_);
lean_ctor_set_uint8(v___x_3614_, sizeof(void*)*3 + 15, v_eprRepairStratification_3609_);
v_tag_3616_ = 0;
struct lean_results_1 _res = {v___x_3614_, v_tag_3616_};
return _res;
}
}
}
else
{
uint8_t v_tag_3619_; 
lean_dec_ref(v_config_2904_);
v_tag_3619_ = 1;
struct lean_results_1 _res = {v___y_3590_, v_tag_3619_};
return _res;
}
}
}
else
{
uint8_t v_tag_3620_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3620_ = 1;
struct lean_results_1 _res = {v___y_3587_, v_tag_3620_};
return _res;
}
}
}
else
{
lean_object* v___x_3621_; lean_object* v___y_3622_; uint8_t v___y_3623_; 
lean_dec_ref(v___x_2922_);
v___x_3621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem___lam__0___closed__37));
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_ConfigItem_addConstInfo(v_item_2905_, v___x_3621_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3622_ = _res.v0;
v___y_3623_ = _res.v1;
}
if (v___y_3623_ == 0)
{
uint8_t v___x_3624_; 
lean_dec(v___y_3622_);
v___x_3624_ = l_Lean_Elab_ConfigEval_ConfigItem_isAnonymous(v___x_2923_);
if (v___x_3624_ == 0)
{
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_item_2914_ = v___x_2923_;
goto v___jp_2913_;
}
else
{
lean_object* v___y_3625_; uint8_t v___y_3626_; 
lean_dec_ref(v___x_2923_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_evalBoolItem(v_item_2905_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
v___y_3625_ = _res.v0;
v___y_3626_ = _res.v1;
}
if (v___y_3626_ == 0)
{
lean_object* v_timeout_3627_; uint8_t v_trimProofs_3628_; uint8_t v_binaryProofs_3629_; uint8_t v_andFlattening_3630_; uint8_t v_embeddedConstraintSubst_3631_; uint8_t v_structures_3632_; uint8_t v_fixedInt_3633_; uint8_t v_enums_3634_; uint8_t v_graphviz_3635_; lean_object* v_maxSteps_3636_; uint8_t v_shortCircuit_3637_; uint8_t v_solverMode_3638_; uint8_t v_uf_3639_; lean_object* v_cegarRounds_3640_; uint8_t v_epr_3641_; uint8_t v_eprSymBreak_3642_; uint8_t v_eprProjections_3643_; uint8_t v_eprRepairStratification_3644_; lean_object* v___x_3646_; uint8_t v_isShared_3647_; uint8_t v_isSharedCheck_3653_; 
v_timeout_3627_ = lean_ctor_get(v_config_2904_, 0);
v_trimProofs_3628_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3);
v_binaryProofs_3629_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 1);
v_andFlattening_3630_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 3);
v_embeddedConstraintSubst_3631_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 4);
v_structures_3632_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 5);
v_fixedInt_3633_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 6);
v_enums_3634_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 7);
v_graphviz_3635_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 8);
v_maxSteps_3636_ = lean_ctor_get(v_config_2904_, 1);
v_shortCircuit_3637_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 9);
v_solverMode_3638_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 10);
v_uf_3639_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 11);
v_cegarRounds_3640_ = lean_ctor_get(v_config_2904_, 2);
v_epr_3641_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 12);
v_eprSymBreak_3642_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 13);
v_eprProjections_3643_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 14);
v_eprRepairStratification_3644_ = lean_ctor_get_uint8(v_config_2904_, sizeof(void*)*3 + 15);
v_isSharedCheck_3653_ = !lean_is_exclusive(v_config_2904_);
if (v_isSharedCheck_3653_ == 0)
{
v___x_3646_ = v_config_2904_;
v_isShared_3647_ = v_isSharedCheck_3653_;
goto v_resetjp_3645_;
}
else
{
lean_inc(v_cegarRounds_3640_);
lean_inc(v_maxSteps_3636_);
lean_inc(v_timeout_3627_);
lean_dec(v_config_2904_);
v___x_3646_ = lean_box(0);
v_isShared_3647_ = v_isSharedCheck_3653_;
goto v_resetjp_3645_;
}
v_resetjp_3645_:
{
lean_object* v___x_3649_; 
if (v_isShared_3647_ == 0)
{
v___x_3649_ = v___x_3646_;
goto v_reusejp_3648_;
}
else
{
lean_object* v_reuseFailAlloc_3652_; 
v_reuseFailAlloc_3652_ = lean_alloc_ctor(0, 3, 16);
lean_ctor_set(v_reuseFailAlloc_3652_, 0, v_timeout_3627_);
lean_ctor_set(v_reuseFailAlloc_3652_, 1, v_maxSteps_3636_);
lean_ctor_set(v_reuseFailAlloc_3652_, 2, v_cegarRounds_3640_);
lean_ctor_set_uint8(v_reuseFailAlloc_3652_, sizeof(void*)*3, v_trimProofs_3628_);
lean_ctor_set_uint8(v_reuseFailAlloc_3652_, sizeof(void*)*3 + 1, v_binaryProofs_3629_);
v___x_3649_ = v_reuseFailAlloc_3652_;
goto v_reusejp_3648_;
}
v_reusejp_3648_:
{
uint8_t v___x_3650_; uint8_t v_tag_3651_; 
v___x_3650_ = lean_unbox(v___y_3625_);
lean_dec(v___y_3625_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 2, v___x_3650_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 3, v_andFlattening_3630_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 4, v_embeddedConstraintSubst_3631_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 5, v_structures_3632_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 6, v_fixedInt_3633_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 7, v_enums_3634_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 8, v_graphviz_3635_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 9, v_shortCircuit_3637_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 10, v_solverMode_3638_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 11, v_uf_3639_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 12, v_epr_3641_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 13, v_eprSymBreak_3642_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 14, v_eprProjections_3643_);
lean_ctor_set_uint8(v___x_3649_, sizeof(void*)*3 + 15, v_eprRepairStratification_3644_);
v_tag_3651_ = 0;
struct lean_results_1 _res = {v___x_3649_, v_tag_3651_};
return _res;
}
}
}
else
{
uint8_t v_tag_3654_; 
lean_dec_ref(v_config_2904_);
v_tag_3654_ = 1;
struct lean_results_1 _res = {v___y_3625_, v_tag_3654_};
return _res;
}
}
}
else
{
uint8_t v_tag_3655_; 
lean_dec_ref(v___x_2923_);
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3655_ = 1;
struct lean_results_1 _res = {v___y_3622_, v_tag_3655_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_config_2904_);
v_item_2914_ = v_item_2905_;
goto v___jp_2913_;
}
}
else
{
uint8_t v_tag_3656_; 
lean_dec_ref(v_item_2905_);
lean_dec_ref(v_config_2904_);
v_tag_3656_ = 1;
struct lean_results_1 _res = {v___y_2919_, v_tag_3656_};
return _res;
}
v___jp_2913_:
{
lean_object* v___x_2915_; 
v___x_2915_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___closed__0));
return l_Lean_Elab_ConfigEval_ConfigItem_throwInvalidOption___redArg(v_item_2914_, v___x_2915_, v___y_2906_, v___y_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0___boxed(lean_object* v_config_3657_, lean_object* v_item_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_){
_start:
{
lean_object* v_res_3666_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___lam__0(v_config_3657_, v_item_3658_, v___y_3659_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_, v___y_3664_);
v_res_3666_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3666_, 0, _res.v0);
}
lean_dec(v___y_3664_);
lean_dec_ref(v___y_3663_);
lean_dec(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec(v___y_3660_);
lean_dec_ref(v___y_3659_);
return v_res_3666_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3669_ = lean_box(0);
v___x_3670_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig_evalExpr___closed__2));
v___x_3671_ = l_Lean_mkConst(v___x_3670_, v___x_3669_);
return v___x_3671_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_3672_; lean_object* v___x_3673_; 
v___x_3672_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0, &l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0_once, _init_l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__0);
v___x_3673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3673_, 0, v___x_3672_);
return v___x_3673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0(lean_object* v_cfg_3674_, lean_object* v_cfgItem_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_){
_start:
{
lean_object* v___x_3683_; 
v___x_3683_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1, &l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___closed__1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_defaultOnErr___redArg(v_cfg_3674_, v_cfgItem_3675_, v___x_3683_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0___boxed(lean_object* v_cfg_3686_, lean_object* v_cfgItem_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_){
_start:
{
lean_object* v_res_3695_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___lam__0(v_cfg_3686_, v_cfgItem_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
v_res_3695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3695_, 0, _res.v0);
}
lean_dec(v___y_3693_);
lean_dec_ref(v___y_3692_);
lean_dec(v___y_3691_);
lean_dec_ref(v___y_3690_);
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
lean_dec(v_cfgItem_3687_);
return v_res_3695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(lean_object* v_cfg_3697_, lean_object* v_init_3698_, uint8_t v_logExceptions_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_, lean_object* v_a_3702_){
_start:
{
lean_object* v_onErr_3704_; lean_object* v_eval_3705_; 
v_onErr_3704_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___closed__0));
v_eval_3705_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabEprConfig_evalConfigItem___closed__0));
if (v_logExceptions_3699_ == 0)
{
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3705_, v_init_3698_, v_cfg_3697_, v_onErr_3704_, v_logExceptions_3699_, v_a_3701_, v_a_3702_);
}
else
{
uint8_t v_recover_3708_; 
v_recover_3708_ = lean_ctor_get_uint8(v_a_3700_, sizeof(void*)*1);
return l_Lean_Elab_ConfigEval_EvalConfigItem_setConfig_x27___redArg(v_eval_3705_, v_init_3698_, v_cfg_3697_, v_onErr_3704_, v_recover_3708_, v_a_3701_, v_a_3702_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg___boxed(lean_object* v_cfg_3711_, lean_object* v_init_3712_, lean_object* v_logExceptions_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_){
_start:
{
uint8_t v_logExceptions_boxed_3718_; lean_object* v_res_3719_; 
v_logExceptions_boxed_3718_ = lean_unbox(v_logExceptions_3713_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(v_cfg_3711_, v_init_3712_, v_logExceptions_boxed_3718_, v_a_3714_, v_a_3715_, v_a_3716_);
v_res_3719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3719_, 0, _res.v0);
}
lean_dec(v_a_3716_);
lean_dec_ref(v_a_3715_);
lean_dec_ref(v_a_3714_);
return v_res_3719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabEprConfig(lean_object* v_cfg_3720_, lean_object* v_init_3721_, uint8_t v_logExceptions_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_, lean_object* v_a_3725_, lean_object* v_a_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_){
_start:
{
return l_Lean_Meta_Tactic_BVDecide_elabEprConfig___redArg(v_cfg_3720_, v_init_3721_, v_logExceptions_3722_, v_a_3723_, v_a_3729_, v_a_3730_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabEprConfig___boxed(lean_object* v_cfg_3734_, lean_object* v_init_3735_, lean_object* v_logExceptions_3736_, lean_object* v_a_3737_, lean_object* v_a_3738_, lean_object* v_a_3739_, lean_object* v_a_3740_, lean_object* v_a_3741_, lean_object* v_a_3742_, lean_object* v_a_3743_, lean_object* v_a_3744_, lean_object* v_a_3745_){
_start:
{
uint8_t v_logExceptions_boxed_3746_; lean_object* v_res_3747_; 
v_logExceptions_boxed_3746_ = lean_unbox(v_logExceptions_3736_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabEprConfig(v_cfg_3734_, v_init_3735_, v_logExceptions_boxed_3746_, v_a_3737_, v_a_3738_, v_a_3739_, v_a_3740_, v_a_3741_, v_a_3742_, v_a_3743_, v_a_3744_);
v_res_3747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3747_, 0, _res.v0);
}
lean_dec(v_a_3744_);
lean_dec_ref(v_a_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_a_3741_);
lean_dec(v_a_3740_);
lean_dec_ref(v_a_3739_);
lean_dec(v_a_3738_);
lean_dec_ref(v_a_3737_);
return v_res_3747_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_3748_; 
v___x_3748_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_3748_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_3749_; lean_object* v___x_3750_; 
v___x_3749_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__0);
v___x_3750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3750_, 0, v___x_3749_);
return v___x_3750_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; 
v___x_3751_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1);
v___x_3752_ = lean_unsigned_to_nat(0u);
v___x_3753_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3753_, 0, v___x_3752_);
lean_ctor_set(v___x_3753_, 1, v___x_3752_);
lean_ctor_set(v___x_3753_, 2, v___x_3752_);
lean_ctor_set(v___x_3753_, 3, v___x_3752_);
lean_ctor_set(v___x_3753_, 4, v___x_3751_);
lean_ctor_set(v___x_3753_, 5, v___x_3751_);
lean_ctor_set(v___x_3753_, 6, v___x_3751_);
lean_ctor_set(v___x_3753_, 7, v___x_3751_);
lean_ctor_set(v___x_3753_, 8, v___x_3751_);
lean_ctor_set(v___x_3753_, 9, v___x_3751_);
lean_ctor_set(v___x_3753_, 10, v___x_3751_);
return v___x_3753_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; 
v___x_3754_ = lean_unsigned_to_nat(32u);
v___x_3755_ = lean_mk_empty_array_with_capacity(v___x_3754_);
v___x_3756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3756_, 0, v___x_3755_);
return v___x_3756_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; 
v___x_3757_ = ((size_t)5ULL);
v___x_3758_ = lean_unsigned_to_nat(0u);
v___x_3759_ = lean_unsigned_to_nat(32u);
v___x_3760_ = lean_mk_empty_array_with_capacity(v___x_3759_);
v___x_3761_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__3);
v___x_3762_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3762_, 0, v___x_3761_);
lean_ctor_set(v___x_3762_, 1, v___x_3760_);
lean_ctor_set(v___x_3762_, 2, v___x_3758_);
lean_ctor_set(v___x_3762_, 3, v___x_3758_);
lean_ctor_set_usize(v___x_3762_, 4, v___x_3757_);
return v___x_3762_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; 
v___x_3763_ = lean_box(1);
v___x_3764_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__4);
v___x_3765_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__1);
v___x_3766_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
lean_ctor_set(v___x_3766_, 1, v___x_3764_);
lean_ctor_set(v___x_3766_, 2, v___x_3763_);
return v___x_3766_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_3768_; lean_object* v___x_3769_; 
v___x_3768_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__6));
v___x_3769_ = l_Lean_stringToMessageData(v___x_3768_);
return v___x_3769_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_3771_; lean_object* v___x_3772_; 
v___x_3771_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__8));
v___x_3772_ = l_Lean_stringToMessageData(v___x_3771_);
return v___x_3772_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11(void){
_start:
{
lean_object* v___x_3774_; lean_object* v___x_3775_; 
v___x_3774_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__10));
v___x_3775_ = l_Lean_stringToMessageData(v___x_3774_);
return v___x_3775_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13(void){
_start:
{
lean_object* v___x_3777_; lean_object* v___x_3778_; 
v___x_3777_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__12));
v___x_3778_ = l_Lean_stringToMessageData(v___x_3777_);
return v___x_3778_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15(void){
_start:
{
lean_object* v___x_3780_; lean_object* v___x_3781_; 
v___x_3780_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__14));
v___x_3781_ = l_Lean_stringToMessageData(v___x_3780_);
return v___x_3781_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17(void){
_start:
{
lean_object* v___x_3783_; lean_object* v___x_3784_; 
v___x_3783_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__16));
v___x_3784_ = l_Lean_stringToMessageData(v___x_3783_);
return v___x_3784_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19(void){
_start:
{
lean_object* v___x_3786_; lean_object* v___x_3787_; 
v___x_3786_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__18));
v___x_3787_ = l_Lean_stringToMessageData(v___x_3786_);
return v___x_3787_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21(void){
_start:
{
lean_object* v___x_3789_; lean_object* v___x_3790_; 
v___x_3789_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__20));
v___x_3790_ = l_Lean_stringToMessageData(v___x_3789_);
return v___x_3790_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23(void){
_start:
{
lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3792_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__22));
v___x_3793_ = l_Lean_stringToMessageData(v___x_3792_);
return v___x_3793_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25(void){
_start:
{
lean_object* v___x_3795_; lean_object* v___x_3796_; 
v___x_3795_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__24));
v___x_3796_ = l_Lean_stringToMessageData(v___x_3795_);
return v___x_3796_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27(void){
_start:
{
lean_object* v___x_3798_; lean_object* v___x_3799_; 
v___x_3798_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__26));
v___x_3799_ = l_Lean_stringToMessageData(v___x_3798_);
return v___x_3799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(lean_object* v_msg_3800_, lean_object* v_declHint_3801_, lean_object* v___y_3802_){
_start:
{
lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v_env_3806_; uint8_t v___x_3807_; 
v___x_3804_ = lean_box(0);
v___x_3805_ = lean_st_ref_get(v___y_3802_);
v_env_3806_ = lean_ctor_get(v___x_3805_, 0);
lean_inc_ref(v_env_3806_);
lean_dec(v___x_3805_);
v___x_3807_ = l_Lean_Name_isAnonymous(v_declHint_3801_);
if (v___x_3807_ == 0)
{
uint8_t v_isExporting_3808_; 
v_isExporting_3808_ = lean_ctor_get_uint8(v_env_3806_, sizeof(void*)*13);
if (v_isExporting_3808_ == 0)
{
uint8_t v_tag_3809_; 
lean_dec_ref(v_env_3806_);
lean_dec(v_declHint_3801_);
v_tag_3809_ = 0;
struct lean_results_1 _res = {v_msg_3800_, v_tag_3809_};
return _res;
}
else
{
lean_object* v___x_3810_; uint8_t v___x_3811_; 
lean_inc_ref(v_env_3806_);
v___x_3810_ = l_Lean_Environment_setExporting(v_env_3806_, v___x_3807_);
v___x_3811_ = l_Lean_Environment_contains(v___x_3810_, v_declHint_3801_, v_isExporting_3808_);
if (v___x_3811_ == 0)
{
uint8_t v_tag_3812_; 
lean_dec_ref(v___x_3810_);
lean_dec_ref(v_env_3806_);
lean_dec(v_declHint_3801_);
v_tag_3812_ = 0;
struct lean_results_1 _res = {v_msg_3800_, v_tag_3812_};
return _res;
}
else
{
lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v_c_3818_; lean_object* v___x_3819_; 
v___x_3813_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2);
v___x_3814_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5);
v___x_3815_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3810_);
v___x_3816_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3816_, 0, v___x_3810_);
lean_ctor_set(v___x_3816_, 1, v___x_3813_);
lean_ctor_set(v___x_3816_, 2, v___x_3814_);
lean_ctor_set(v___x_3816_, 3, v___x_3815_);
lean_inc(v_declHint_3801_);
v___x_3817_ = l_Lean_MessageData_ofConstName(v_declHint_3801_, v___x_3807_);
v_c_3818_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3818_, 0, v___x_3816_);
lean_ctor_set(v_c_3818_, 1, v___x_3817_);
v___x_3819_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3810_, v_declHint_3801_);
lean_dec_ref(v___x_3810_);
if (!lean_is_scalar(v___x_3819_))
{
lean_object* v_val_3827_; lean_object* v___x_3828_; lean_object* v_modules_3829_; lean_object* v_moduleNames_3830_; lean_object* v_mod_3831_; uint8_t v___x_3844_; 
v_val_3827_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_val_3827_);
lean_dec_ref_known(v___x_3819_, 1);
v___x_3828_ = l_Lean_Environment_header(v_env_3806_);
lean_dec_ref(v_env_3806_);
v_modules_3829_ = lean_ctor_get(v___x_3828_, 3);
lean_inc_ref(v_modules_3829_);
v_moduleNames_3830_ = lean_ctor_get(v___x_3828_, 4);
lean_inc_ref(v_moduleNames_3830_);
lean_dec_ref(v___x_3828_);
v_mod_3831_ = lean_array_get(v___x_3804_, v_moduleNames_3830_, v_val_3827_);
lean_dec_ref(v_moduleNames_3830_);
v___x_3844_ = l_Lean_isPrivateName(v_declHint_3801_);
lean_dec(v_declHint_3801_);
if (v___x_3844_ == 0)
{
lean_object* v___x_3845_; uint8_t v___x_3846_; 
v___x_3845_ = lean_array_get_size(v_modules_3829_);
v___x_3846_ = lean_nat_dec_lt(v_val_3827_, v___x_3845_);
if (v___x_3846_ == 0)
{
lean_dec_ref(v_modules_3829_);
lean_dec(v_val_3827_);
goto v___jp_3832_;
}
else
{
lean_object* v___x_3847_; lean_object* v_toImport_3848_; uint8_t v_isExported_3849_; 
v___x_3847_ = lean_array_fget(v_modules_3829_, v_val_3827_);
lean_dec(v_val_3827_);
lean_dec_ref(v_modules_3829_);
v_toImport_3848_ = lean_ctor_get(v___x_3847_, 0);
lean_inc_ref(v_toImport_3848_);
lean_dec(v___x_3847_);
v_isExported_3849_ = lean_ctor_get_uint8(v_toImport_3848_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3848_);
if (v_isExported_3849_ == 0)
{
goto v___jp_3832_;
}
else
{
lean_object* v___x_3850_; lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; lean_object* v___x_3856_; lean_object* v___x_3857_; lean_object* v___x_3858_; lean_object* v___x_3859_; lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; uint8_t v_tag_3863_; 
v___x_3850_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__17);
v___x_3851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3851_, 0, v___x_3850_);
lean_ctor_set(v___x_3851_, 1, v_c_3818_);
v___x_3852_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__19);
v___x_3853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3853_, 0, v___x_3851_);
lean_ctor_set(v___x_3853_, 1, v___x_3852_);
v___x_3854_ = l_Lean_MessageData_ofName(v_mod_3831_);
lean_inc_ref(v___x_3854_);
v___x_3855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3855_, 0, v___x_3853_);
lean_ctor_set(v___x_3855_, 1, v___x_3854_);
v___x_3856_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__21);
v___x_3857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3857_, 0, v___x_3855_);
lean_ctor_set(v___x_3857_, 1, v___x_3856_);
v___x_3858_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3858_, 0, v___x_3857_);
lean_ctor_set(v___x_3858_, 1, v___x_3854_);
v___x_3859_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__23);
v___x_3860_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3860_, 0, v___x_3858_);
lean_ctor_set(v___x_3860_, 1, v___x_3859_);
v___x_3861_ = l_Lean_MessageData_note(v___x_3860_);
v___x_3862_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3862_, 0, v_msg_3800_);
lean_ctor_set(v___x_3862_, 1, v___x_3861_);
v_tag_3863_ = 0;
struct lean_results_1 _res = {v___x_3862_, v_tag_3863_};
return _res;
}
}
}
else
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; uint8_t v_tag_3874_; 
lean_dec_ref(v_modules_3829_);
lean_dec(v_val_3827_);
v___x_3864_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7);
v___x_3865_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3865_, 0, v___x_3864_);
lean_ctor_set(v___x_3865_, 1, v_c_3818_);
v___x_3866_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__25);
v___x_3867_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3867_, 0, v___x_3865_);
lean_ctor_set(v___x_3867_, 1, v___x_3866_);
v___x_3868_ = l_Lean_MessageData_ofName(v_mod_3831_);
v___x_3869_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3869_, 0, v___x_3867_);
lean_ctor_set(v___x_3869_, 1, v___x_3868_);
v___x_3870_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__27);
v___x_3871_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3871_, 0, v___x_3869_);
lean_ctor_set(v___x_3871_, 1, v___x_3870_);
v___x_3872_ = l_Lean_MessageData_note(v___x_3871_);
v___x_3873_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3873_, 0, v_msg_3800_);
lean_ctor_set(v___x_3873_, 1, v___x_3872_);
v_tag_3874_ = 0;
struct lean_results_1 _res = {v___x_3873_, v_tag_3874_};
return _res;
}
v___jp_3832_:
{
lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3842_; uint8_t v_tag_3843_; 
v___x_3833_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__11);
v___x_3834_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3834_, 0, v___x_3833_);
lean_ctor_set(v___x_3834_, 1, v_c_3818_);
v___x_3835_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__13);
v___x_3836_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3836_, 0, v___x_3834_);
lean_ctor_set(v___x_3836_, 1, v___x_3835_);
v___x_3837_ = l_Lean_MessageData_ofName(v_mod_3831_);
v___x_3838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3838_, 0, v___x_3836_);
lean_ctor_set(v___x_3838_, 1, v___x_3837_);
v___x_3839_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__15);
v___x_3840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3838_);
lean_ctor_set(v___x_3840_, 1, v___x_3839_);
v___x_3841_ = l_Lean_MessageData_note(v___x_3840_);
v___x_3842_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3842_, 0, v_msg_3800_);
lean_ctor_set(v___x_3842_, 1, v___x_3841_);
v_tag_3843_ = 0;
struct lean_results_1 _res = {v___x_3842_, v_tag_3843_};
return _res;
}
}
else
{
lean_object* v___x_3820_; lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; uint8_t v_tag_3826_; 
lean_dec_ref(v_env_3806_);
lean_dec(v_declHint_3801_);
v___x_3820_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__7);
v___x_3821_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3821_, 0, v___x_3820_);
lean_ctor_set(v___x_3821_, 1, v_c_3818_);
v___x_3822_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__9);
v___x_3823_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3823_, 0, v___x_3821_);
lean_ctor_set(v___x_3823_, 1, v___x_3822_);
v___x_3824_ = l_Lean_MessageData_note(v___x_3823_);
v___x_3825_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3825_, 0, v_msg_3800_);
lean_ctor_set(v___x_3825_, 1, v___x_3824_);
v_tag_3826_ = 0;
struct lean_results_1 _res = {v___x_3825_, v_tag_3826_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3875_; 
lean_dec_ref(v_env_3806_);
lean_dec(v_declHint_3801_);
v_tag_3875_ = 0;
struct lean_results_1 _res = {v_msg_3800_, v_tag_3875_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___boxed(lean_object* v_msg_3876_, lean_object* v_declHint_3877_, lean_object* v___y_3878_, lean_object* v___y_3879_){
_start:
{
lean_object* v_res_3880_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_msg_3876_, v_declHint_3877_, v___y_3878_);
v_res_3880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3880_, 0, _res.v0);
}
lean_dec(v___y_3878_);
return v_res_3880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_msg_3881_, lean_object* v_declHint_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_){
_start:
{
lean_object* v___y_3886_; uint8_t v___y_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; uint8_t v_tag_3890_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_msg_3881_, v_declHint_3882_, v___y_3884_);
v___y_3886_ = _res.v0;
v___y_3887_ = _res.v1;
}
v___x_3888_ = l_Lean_unknownIdentifierMessageTag;
v___x_3889_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3889_, 0, v___x_3888_);
lean_ctor_set(v___x_3889_, 1, v___y_3886_);
v_tag_3890_ = 0;
struct lean_results_1 _res = {v___x_3889_, v_tag_3890_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_msg_3891_, lean_object* v_declHint_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_){
_start:
{
lean_object* v_res_3896_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5(v_msg_3891_, v_declHint_3892_, v___y_3893_, v___y_3894_);
v_res_3896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3896_, 0, _res.v0);
}
lean_dec(v___y_3894_);
lean_dec_ref(v___y_3893_);
return v_res_3896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9(lean_object* v_msgData_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_){
_start:
{
lean_object* v___x_3901_; lean_object* v_toCold_3902_; lean_object* v_env_3903_; lean_object* v_options_3904_; uint8_t v___x_3905_; lean_object* v_env_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___x_3912_; uint8_t v_tag_3913_; 
v___x_3901_ = lean_st_ref_get(v___y_3899_);
v_toCold_3902_ = lean_ctor_get(v___y_3898_, 0);
v_env_3903_ = lean_ctor_get(v___x_3901_, 0);
lean_inc_ref(v_env_3903_);
lean_dec(v___x_3901_);
v_options_3904_ = lean_ctor_get(v_toCold_3902_, 2);
v___x_3905_ = 0;
v_env_3906_ = l_Lean_Environment_setRecordingDeps(v_env_3903_, v___x_3905_);
v___x_3907_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__2);
v___x_3908_ = lean_unsigned_to_nat(32u);
v___x_3909_ = lean_mk_empty_array_with_capacity(v___x_3908_);
lean_dec_ref(v___x_3909_);
v___x_3910_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg___closed__5);
lean_inc_ref(v_options_3904_);
v___x_3911_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3911_, 0, v_env_3906_);
lean_ctor_set(v___x_3911_, 1, v___x_3907_);
lean_ctor_set(v___x_3911_, 2, v___x_3910_);
lean_ctor_set(v___x_3911_, 3, v_options_3904_);
v___x_3912_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3912_, 0, v___x_3911_);
lean_ctor_set(v___x_3912_, 1, v_msgData_3897_);
v_tag_3913_ = 0;
struct lean_results_1 _res = {v___x_3912_, v_tag_3913_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9___boxed(lean_object* v_msgData_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_){
_start:
{
lean_object* v_res_3918_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9(v_msgData_3914_, v___y_3915_, v___y_3916_);
v_res_3918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3918_, 0, _res.v0);
}
lean_dec(v___y_3916_);
lean_dec_ref(v___y_3915_);
return v_res_3918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(lean_object* v_msg_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_){
_start:
{
lean_object* v_ref_3923_; lean_object* v___y_3924_; uint8_t v___y_3925_; lean_object* v___x_3926_; uint8_t v_tag_3927_; 
v_ref_3923_ = lean_ctor_get(v___y_3920_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8_spec__9(v_msg_3919_, v___y_3920_, v___y_3921_);
v___y_3924_ = _res.v0;
v___y_3925_ = _res.v1;
}
lean_inc(v_ref_3923_);
v___x_3926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3926_, 0, v_ref_3923_);
lean_ctor_set(v___x_3926_, 1, v___y_3924_);
v_tag_3927_ = 1;
struct lean_results_1 _res = {v___x_3926_, v_tag_3927_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg___boxed(lean_object* v_msg_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
lean_object* v_res_3932_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(v_msg_3928_, v___y_3929_, v___y_3930_);
v_res_3932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3932_, 0, _res.v0);
}
lean_dec(v___y_3930_);
lean_dec_ref(v___y_3929_);
return v_res_3932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_ref_3933_, lean_object* v_msg_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
lean_object* v_toCold_3938_; lean_object* v_currRecDepth_3939_; lean_object* v_ref_3940_; uint16_t v_optionFlags_3941_; uint8_t v_suppressElabErrors_3942_; uint8_t v_checkDeprecated_3943_; uint8_t v_isRecordingDeps_3944_; lean_object* v_ref_3945_; lean_object* v___x_3946_; lean_object* v___y_3947_; uint8_t v___y_3948_; 
v_toCold_3938_ = lean_ctor_get(v___y_3935_, 0);
v_currRecDepth_3939_ = lean_ctor_get(v___y_3935_, 1);
v_ref_3940_ = lean_ctor_get(v___y_3935_, 2);
v_optionFlags_3941_ = lean_ctor_get_uint16(v___y_3935_, sizeof(void*)*3);
v_suppressElabErrors_3942_ = lean_ctor_get_uint8(v___y_3935_, sizeof(void*)*3 + 2);
v_checkDeprecated_3943_ = lean_ctor_get_uint8(v___y_3935_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3944_ = lean_ctor_get_uint8(v___y_3935_, sizeof(void*)*3 + 4);
v_ref_3945_ = l_Lean_replaceRef(v_ref_3933_, v_ref_3940_);
lean_inc(v_currRecDepth_3939_);
lean_inc_ref(v_toCold_3938_);
v___x_3946_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3946_, 0, v_toCold_3938_);
lean_ctor_set(v___x_3946_, 1, v_currRecDepth_3939_);
lean_ctor_set(v___x_3946_, 2, v_ref_3945_);
lean_ctor_set_uint16(v___x_3946_, sizeof(void*)*3, v_optionFlags_3941_);
lean_ctor_set_uint8(v___x_3946_, sizeof(void*)*3 + 2, v_suppressElabErrors_3942_);
lean_ctor_set_uint8(v___x_3946_, sizeof(void*)*3 + 3, v_checkDeprecated_3943_);
lean_ctor_set_uint8(v___x_3946_, sizeof(void*)*3 + 4, v_isRecordingDeps_3944_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(v_msg_3934_, v___x_3946_, v___y_3936_);
v___y_3947_ = _res.v0;
v___y_3948_ = _res.v1;
}
lean_dec_ref_known(v___x_3946_, 3);
struct lean_results_1 _res = {v___y_3947_, v___y_3948_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_ref_3949_, lean_object* v_msg_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_){
_start:
{
lean_object* v_res_3954_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_3949_, v_msg_3950_, v___y_3951_, v___y_3952_);
v_res_3954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3954_, 0, _res.v0);
}
lean_dec(v___y_3952_);
lean_dec_ref(v___y_3951_);
lean_dec(v_ref_3949_);
return v_res_3954_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_3955_, lean_object* v_msg_3956_, lean_object* v_declHint_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
lean_object* v___y_3961_; uint8_t v___y_3962_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5(v_msg_3956_, v_declHint_3957_, v___y_3958_, v___y_3959_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_3955_, v___y_3961_, v___y_3958_, v___y_3959_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_3965_, lean_object* v_msg_3966_, lean_object* v_declHint_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_){
_start:
{
lean_object* v_res_3971_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3965_, v_msg_3966_, v_declHint_3967_, v___y_3968_, v___y_3969_);
v_res_3971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3971_, 0, _res.v0);
}
lean_dec(v___y_3969_);
lean_dec_ref(v___y_3968_);
lean_dec(v_ref_3965_);
return v_res_3971_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3973_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_3974_ = l_Lean_stringToMessageData(v___x_3973_);
return v___x_3974_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_3975_, lean_object* v_constName_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
lean_object* v___x_3980_; uint8_t v___x_3981_; lean_object* v___x_3982_; lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3980_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_3981_ = 0;
lean_inc(v_constName_3976_);
v___x_3982_ = l_Lean_MessageData_ofConstName(v_constName_3976_, v___x_3981_);
v___x_3983_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3983_, 0, v___x_3980_);
lean_ctor_set(v___x_3983_, 1, v___x_3982_);
v___x_3984_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
v___x_3985_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3985_, 0, v___x_3983_);
lean_ctor_set(v___x_3985_, 1, v___x_3984_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3975_, v___x_3985_, v_constName_3976_, v___y_3977_, v___y_3978_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_3988_, lean_object* v_constName_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_){
_start:
{
lean_object* v_res_3993_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg(v_ref_3988_, v_constName_3989_, v___y_3990_, v___y_3991_);
v_res_3993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3993_, 0, _res.v0);
}
lean_dec(v___y_3991_);
lean_dec_ref(v___y_3990_);
lean_dec(v_ref_3988_);
return v_res_3993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg(lean_object* v_constName_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_){
_start:
{
lean_object* v_ref_3998_; 
v_ref_3998_ = lean_ctor_get(v___y_3995_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg(v_ref_3998_, v_constName_3994_, v___y_3995_, v___y_3996_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg___boxed(lean_object* v_constName_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_){
_start:
{
lean_object* v_res_4005_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg(v_constName_4001_, v___y_4002_, v___y_4003_);
v_res_4005_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4005_, 0, _res.v0);
}
lean_dec(v___y_4003_);
lean_dec_ref(v___y_4002_);
return v_res_4005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(lean_object* v_constName_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_){
_start:
{
lean_object* v___x_4010_; lean_object* v_env_4011_; uint8_t v___x_4012_; lean_object* v___x_4013_; 
v___x_4010_ = lean_st_ref_get(v___y_4008_);
v_env_4011_ = lean_ctor_get(v___x_4010_, 0);
lean_inc_ref(v_env_4011_);
lean_dec(v___x_4010_);
v___x_4012_ = 0;
v___x_4013_ = l_Lean_Environment_find_x3f(v_env_4011_, v_constName_4006_, v___x_4012_);
lean_dec_ref(v_env_4011_);
if (!lean_is_scalar(v___x_4013_))
{
lean_object* v_val_4016_; uint8_t v_tag_4017_; 
lean_dec(v_constName_4006_);
v_val_4016_ = lean_ctor_get(v___x_4013_, 0);
lean_inc(v_val_4016_);
lean_dec_ref_known(v___x_4013_, 1);
v_tag_4017_ = 0;
struct lean_results_1 _res = {v_val_4016_, v_tag_4017_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg(v_constName_4006_, v___y_4007_, v___y_4008_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0___boxed(lean_object* v_constName_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_){
_start:
{
lean_object* v_res_4022_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(v_constName_4018_, v___y_4019_, v___y_4020_);
v_res_4022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4022_, 0, _res.v0);
}
lean_dec(v___y_4020_);
lean_dec_ref(v___y_4019_);
return v_res_4022_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2(uint8_t v___x_4023_, lean_object* v_x_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_){
_start:
{
if (!lean_is_scalar(v_x_4024_))
{
lean_object* v_head_4031_; lean_object* v_tail_4032_; lean_object* v___y_4034_; uint8_t v_a_4035_; lean_object* v___x_4038_; lean_object* v___y_4039_; uint8_t v___y_4040_; 
v_head_4031_ = lean_ctor_get(v_x_4024_, 0);
lean_inc(v_head_4031_);
v_tail_4032_ = lean_ctor_get(v_x_4024_, 1);
lean_inc(v_tail_4032_);
lean_dec_ref_known(v_x_4024_, 2);
v___x_4038_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(v_head_4031_, v___y_4025_, v___y_4026_);
v___y_4039_ = _res.v0;
v___y_4040_ = _res.v1;
}
if (v___y_4040_ == 0)
{
if (lean_obj_tag(v___y_4039_) == 6)
{
lean_object* v_val_4041_; lean_object* v___x_4043_; uint8_t v_isShared_4044_; uint8_t v_isSharedCheck_4051_; 
v_val_4041_ = lean_ctor_get(v___y_4039_, 0);
v_isSharedCheck_4051_ = !lean_is_exclusive(v___y_4039_);
if (v_isSharedCheck_4051_ == 0)
{
v___x_4043_ = v___y_4039_;
v_isShared_4044_ = v_isSharedCheck_4051_;
goto v_resetjp_4042_;
}
else
{
lean_inc(v_val_4041_);
lean_dec(v___y_4039_);
v___x_4043_ = lean_box(0);
v_isShared_4044_ = v_isSharedCheck_4051_;
goto v_resetjp_4042_;
}
v_resetjp_4042_:
{
lean_object* v_numFields_4045_; uint8_t v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4049_; 
v_numFields_4045_ = lean_ctor_get(v_val_4041_, 4);
lean_inc(v_numFields_4045_);
lean_dec_ref(v_val_4041_);
v___x_4046_ = lean_nat_dec_eq(v_numFields_4045_, v___x_4038_);
lean_dec(v_numFields_4045_);
v___x_4047_ = lean_box(v___x_4046_);
if (v_isShared_4044_ == 0)
{
lean_ctor_set_tag(v___x_4043_, 0);
lean_ctor_set(v___x_4043_, 0, v___x_4047_);
v___x_4049_ = v___x_4043_;
goto v_reusejp_4048_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v___x_4047_);
v___x_4049_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4048_;
}
v_reusejp_4048_:
{
v___y_4034_ = v___x_4049_;
v_a_4035_ = v___x_4046_;
goto v___jp_4033_;
}
}
}
else
{
lean_object* v___x_4052_; lean_object* v___x_4053_; 
lean_dec(v___y_4039_);
v___x_4052_ = lean_box(v___x_4023_);
v___x_4053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4053_, 0, v___x_4052_);
v___y_4034_ = v___x_4053_;
v_a_4035_ = v___x_4023_;
goto v___jp_4033_;
}
}
else
{
uint8_t v_tag_4054_; 
lean_dec(v_tail_4032_);
v_tag_4054_ = 1;
struct lean_results_1 _res = {v___y_4039_, v_tag_4054_};
return _res;
}
v___jp_4033_:
{
if (v_a_4035_ == 0)
{
lean_dec(v_tail_4032_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4034_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4034_);
lean_dec_ref(v___y_4034_);
return _res;
}
else
{
lean_dec_ref(v___y_4034_);
v_x_4024_ = v_tail_4032_;
goto _start;
}
}
}
else
{
uint8_t v___x_4028_; uint8_t v_tag_4029_; lean_object* v___x_4030_; 
v___x_4028_ = 1;
v_tag_4029_ = 0;
v___x_4030_ = lean_box(v___x_4028_);
struct lean_results_1 _res = {v___x_4030_, v_tag_4029_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2___boxed(lean_object* v___x_4055_, lean_object* v_x_4056_, lean_object* v___y_4057_, lean_object* v___y_4058_, lean_object* v___y_4059_){
_start:
{
uint8_t v___x_3629__boxed_4060_; lean_object* v_res_4061_; 
v___x_3629__boxed_4060_ = lean_unbox(v___x_4055_);
{
struct lean_results_1 _res = l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2(v___x_3629__boxed_4060_, v_x_4056_, v___y_4057_, v___y_4058_);
v_res_4061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4061_, 0, _res.v0);
}
lean_dec(v___y_4058_);
lean_dec_ref(v___y_4057_);
return v_res_4061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1(lean_object* v_declName_4062_, lean_object* v___y_4063_, lean_object* v___y_4064_){
_start:
{
lean_object* v___y_4066_; uint8_t v___y_4067_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(v_declName_4062_, v___y_4063_, v___y_4064_);
v___y_4066_ = _res.v0;
v___y_4067_ = _res.v1;
}
if (v___y_4067_ == 0)
{
if (lean_obj_tag(v___y_4066_) == 5)
{
lean_object* v_val_4068_; lean_object* v_toConstantVal_4069_; lean_object* v_numParams_4070_; lean_object* v_numIndices_4071_; lean_object* v_ctors_4072_; uint8_t v_isRec_4073_; uint8_t v_isUnsafe_4074_; lean_object* v_type_4075_; uint8_t v___x_4076_; 
v_val_4068_ = lean_ctor_get(v___y_4066_, 0);
lean_inc_ref(v_val_4068_);
lean_dec_ref_known(v___y_4066_, 1);
v_toConstantVal_4069_ = lean_ctor_get(v_val_4068_, 0);
v_numParams_4070_ = lean_ctor_get(v_val_4068_, 1);
lean_inc(v_numParams_4070_);
v_numIndices_4071_ = lean_ctor_get(v_val_4068_, 2);
lean_inc(v_numIndices_4071_);
v_ctors_4072_ = lean_ctor_get(v_val_4068_, 4);
lean_inc(v_ctors_4072_);
v_isRec_4073_ = lean_ctor_get_uint8(v_val_4068_, sizeof(void*)*6);
v_isUnsafe_4074_ = lean_ctor_get_uint8(v_val_4068_, sizeof(void*)*6 + 1);
v_type_4075_ = lean_ctor_get(v_toConstantVal_4069_, 2);
v___x_4076_ = l_Lean_Expr_isProp(v_type_4075_);
if (v___x_4076_ == 0)
{
lean_object* v___x_4077_; lean_object* v___x_4078_; uint8_t v___x_4079_; 
v___x_4077_ = l_Lean_InductiveVal_numTypeFormers(v_val_4068_);
lean_dec_ref(v_val_4068_);
v___x_4078_ = lean_unsigned_to_nat(1u);
v___x_4079_ = lean_nat_dec_eq(v___x_4077_, v___x_4078_);
lean_dec(v___x_4077_);
if (v___x_4079_ == 0)
{
uint8_t v_tag_4080_; lean_object* v___x_4081_; 
lean_dec(v_ctors_4072_);
lean_dec(v_numIndices_4071_);
lean_dec(v_numParams_4070_);
v_tag_4080_ = 0;
v___x_4081_ = lean_box(v___x_4079_);
struct lean_results_1 _res = {v___x_4081_, v_tag_4080_};
return _res;
}
else
{
lean_object* v___x_4082_; uint8_t v___x_4083_; 
v___x_4082_ = lean_unsigned_to_nat(0u);
v___x_4083_ = lean_nat_dec_eq(v_numIndices_4071_, v___x_4082_);
lean_dec(v_numIndices_4071_);
if (v___x_4083_ == 0)
{
uint8_t v_tag_4084_; lean_object* v___x_4085_; 
lean_dec(v_ctors_4072_);
lean_dec(v_numParams_4070_);
v_tag_4084_ = 0;
v___x_4085_ = lean_box(v___x_4083_);
struct lean_results_1 _res = {v___x_4085_, v_tag_4084_};
return _res;
}
else
{
uint8_t v___x_4086_; 
v___x_4086_ = lean_nat_dec_eq(v_numParams_4070_, v___x_4082_);
lean_dec(v_numParams_4070_);
if (v___x_4086_ == 0)
{
uint8_t v_tag_4087_; lean_object* v___x_4088_; 
lean_dec(v_ctors_4072_);
v_tag_4087_ = 0;
v___x_4088_ = lean_box(v___x_4086_);
struct lean_results_1 _res = {v___x_4088_, v_tag_4087_};
return _res;
}
else
{
uint8_t v___x_4089_; 
v___x_4089_ = l_List_isEmpty___redArg(v_ctors_4072_);
if (v___x_4089_ == 0)
{
if (v_isRec_4073_ == 0)
{
if (v_isUnsafe_4074_ == 0)
{
return l_List_allM___at___00Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1_spec__2(v_isUnsafe_4074_, v_ctors_4072_, v___y_4063_, v___y_4064_);
}
else
{
uint8_t v_tag_4092_; lean_object* v___x_4093_; 
lean_dec(v_ctors_4072_);
v_tag_4092_ = 0;
v___x_4093_ = lean_box(v_isRec_4073_);
struct lean_results_1 _res = {v___x_4093_, v_tag_4092_};
return _res;
}
}
else
{
uint8_t v_tag_4094_; lean_object* v___x_4095_; 
lean_dec(v_ctors_4072_);
v_tag_4094_ = 0;
v___x_4095_ = lean_box(v___x_4089_);
struct lean_results_1 _res = {v___x_4095_, v_tag_4094_};
return _res;
}
}
else
{
uint8_t v_tag_4096_; lean_object* v___x_4097_; 
lean_dec(v_ctors_4072_);
v_tag_4096_ = 0;
v___x_4097_ = lean_box(v___x_4076_);
struct lean_results_1 _res = {v___x_4097_, v_tag_4096_};
return _res;
}
}
}
}
}
else
{
uint8_t v___x_4098_; uint8_t v_tag_4099_; lean_object* v___x_4100_; 
lean_dec(v_ctors_4072_);
lean_dec(v_numIndices_4071_);
lean_dec(v_numParams_4070_);
lean_dec_ref(v_val_4068_);
v___x_4098_ = 0;
v_tag_4099_ = 0;
v___x_4100_ = lean_box(v___x_4098_);
struct lean_results_1 _res = {v___x_4100_, v_tag_4099_};
return _res;
}
}
else
{
uint8_t v___x_4101_; uint8_t v_tag_4102_; lean_object* v___x_4103_; 
lean_dec(v___y_4066_);
v___x_4101_ = 0;
v_tag_4102_ = 0;
v___x_4103_ = lean_box(v___x_4101_);
struct lean_results_1 _res = {v___x_4103_, v_tag_4102_};
return _res;
}
}
else
{
uint8_t v_tag_4104_; 
v_tag_4104_ = 1;
struct lean_results_1 _res = {v___y_4066_, v_tag_4104_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1___boxed(lean_object* v_declName_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_){
_start:
{
lean_object* v_res_4109_; 
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1(v_declName_4105_, v___y_4106_, v___y_4107_);
v_res_4109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4109_, 0, _res.v0);
}
lean_dec(v___y_4107_);
lean_dec_ref(v___y_4106_);
return v_res_4109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(lean_object* v_cfg_4110_, lean_object* v_declName_4111_, lean_object* v_a_4112_, lean_object* v_a_4113_){
_start:
{
uint8_t v_structures_4115_; uint8_t v_enums_4116_; uint8_t v_a_4118_; 
v_structures_4115_ = lean_ctor_get_uint8(v_cfg_4110_, sizeof(void*)*3 + 5);
v_enums_4116_ = lean_ctor_get_uint8(v_cfg_4110_, sizeof(void*)*3 + 7);
if (v_enums_4116_ == 0)
{
v_a_4118_ = v_enums_4116_;
goto v___jp_4117_;
}
else
{
lean_object* v___y_4139_; uint8_t v___y_4140_; 
lean_inc(v_declName_4111_);
{
struct lean_results_1 _res = l_Lean_isEnumType___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__1(v_declName_4111_, v_a_4112_, v_a_4113_);
v___y_4139_ = _res.v0;
v___y_4140_ = _res.v1;
}
if (v___y_4140_ == 0)
{
uint8_t v___x_4141_; 
v___x_4141_ = lean_unbox(v___y_4139_);
if (v___x_4141_ == 0)
{
uint8_t v___x_4142_; 
v___x_4142_ = lean_unbox(v___y_4139_);
lean_dec(v___y_4139_);
v_a_4118_ = v___x_4142_;
goto v___jp_4117_;
}
else
{
uint8_t v_tag_4143_; lean_object* v___x_4144_; 
lean_dec(v___y_4139_);
lean_dec(v_declName_4111_);
v_tag_4143_ = 0;
v___x_4144_ = lean_box(v_enums_4116_);
struct lean_results_1 _res = {v___x_4144_, v_tag_4143_};
return _res;
}
}
else
{
lean_dec(v_declName_4111_);
struct lean_results_1 _res = {v___y_4139_, v___y_4140_};
return _res;
}
}
v___jp_4117_:
{
lean_object* v___x_4119_; 
v___x_4119_ = lean_st_ref_get(v_a_4113_);
if (v_structures_4115_ == 0)
{
uint8_t v_tag_4120_; lean_object* v___x_4121_; 
lean_dec(v___x_4119_);
lean_dec(v_declName_4111_);
v_tag_4120_ = 0;
v___x_4121_ = lean_box(v_a_4118_);
struct lean_results_1 _res = {v___x_4121_, v_tag_4120_};
return _res;
}
else
{
if (v_a_4118_ == 0)
{
lean_object* v_env_4122_; uint8_t v___x_4123_; 
v_env_4122_ = lean_ctor_get(v___x_4119_, 0);
lean_inc_ref(v_env_4122_);
lean_dec(v___x_4119_);
lean_inc(v_declName_4111_);
v___x_4123_ = l_Lean_isStructure(v_env_4122_, v_declName_4111_);
lean_dec_ref(v_env_4122_);
if (v___x_4123_ == 0)
{
uint8_t v_tag_4124_; lean_object* v___x_4125_; 
lean_dec(v_declName_4111_);
v_tag_4124_ = 0;
v___x_4125_ = lean_box(v_a_4118_);
struct lean_results_1 _res = {v___x_4125_, v_tag_4124_};
return _res;
}
else
{
lean_object* v___y_4126_; uint8_t v___y_4127_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0(v_declName_4111_, v_a_4112_, v_a_4113_);
v___y_4126_ = _res.v0;
v___y_4127_ = _res.v1;
}
if (v___y_4127_ == 0)
{
if (lean_obj_tag(v___y_4126_) == 5)
{
lean_object* v_val_4128_; uint8_t v_isRec_4129_; 
v_val_4128_ = lean_ctor_get(v___y_4126_, 0);
lean_inc_ref(v_val_4128_);
lean_dec_ref_known(v___y_4126_, 1);
v_isRec_4129_ = lean_ctor_get_uint8(v_val_4128_, sizeof(void*)*6);
lean_dec_ref(v_val_4128_);
if (v_isRec_4129_ == 0)
{
uint8_t v_tag_4130_; lean_object* v___x_4131_; 
v_tag_4130_ = 0;
v___x_4131_ = lean_box(v___x_4123_);
struct lean_results_1 _res = {v___x_4131_, v_tag_4130_};
return _res;
}
else
{
uint8_t v_tag_4132_; lean_object* v___x_4133_; 
v_tag_4132_ = 0;
v___x_4133_ = lean_box(v_a_4118_);
struct lean_results_1 _res = {v___x_4133_, v_tag_4132_};
return _res;
}
}
else
{
uint8_t v_tag_4134_; lean_object* v___x_4135_; 
lean_dec(v___y_4126_);
v_tag_4134_ = 0;
v___x_4135_ = lean_box(v_a_4118_);
struct lean_results_1 _res = {v___x_4135_, v_tag_4134_};
return _res;
}
}
else
{
uint8_t v_tag_4136_; 
v_tag_4136_ = 1;
struct lean_results_1 _res = {v___y_4126_, v_tag_4136_};
return _res;
}
}
}
else
{
uint8_t v_tag_4137_; lean_object* v___x_4138_; 
lean_dec(v___x_4119_);
lean_dec(v_declName_4111_);
v_tag_4137_ = 0;
v___x_4138_ = lean_box(v_a_4118_);
struct lean_results_1 _res = {v___x_4138_, v_tag_4137_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType___boxed(lean_object* v_cfg_4145_, lean_object* v_declName_4146_, lean_object* v_a_4147_, lean_object* v_a_4148_, lean_object* v_a_4149_){
_start:
{
lean_object* v_res_4150_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(v_cfg_4145_, v_declName_4146_, v_a_4147_, v_a_4148_);
v_res_4150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4150_, 0, _res.v0);
}
lean_dec(v_a_4148_);
lean_dec_ref(v_a_4147_);
lean_dec_ref(v_cfg_4145_);
return v_res_4150_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0(lean_object* v_00_u03b1_4151_, lean_object* v_constName_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___redArg(v_constName_4152_, v___y_4153_, v___y_4154_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_4158_, lean_object* v_constName_4159_, lean_object* v___y_4160_, lean_object* v___y_4161_, lean_object* v___y_4162_){
_start:
{
lean_object* v_res_4163_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0(v_00_u03b1_4158_, v_constName_4159_, v___y_4160_, v___y_4161_);
v_res_4163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4163_, 0, _res.v0);
}
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
return v_res_4163_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_4164_, lean_object* v_ref_4165_, lean_object* v_constName_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___redArg(v_ref_4165_, v_constName_4166_, v___y_4167_, v___y_4168_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_4172_, lean_object* v_ref_4173_, lean_object* v_constName_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_){
_start:
{
lean_object* v_res_4178_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1(v_00_u03b1_4172_, v_ref_4173_, v_constName_4174_, v___y_4175_, v___y_4176_);
v_res_4178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4178_, 0, _res.v0);
}
lean_dec(v___y_4176_);
lean_dec_ref(v___y_4175_);
lean_dec(v_ref_4173_);
return v_res_4178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_4179_, lean_object* v_ref_4180_, lean_object* v_msg_4181_, lean_object* v_declHint_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_4180_, v_msg_4181_, v_declHint_4182_, v___y_4183_, v___y_4184_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_4188_, lean_object* v_ref_4189_, lean_object* v_msg_4190_, lean_object* v_declHint_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v_res_4195_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_4188_, v_ref_4189_, v_msg_4190_, v_declHint_4191_, v___y_4192_, v___y_4193_);
v_res_4195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4195_, 0, _res.v0);
}
lean_dec(v___y_4193_);
lean_dec_ref(v___y_4192_);
lean_dec(v_ref_4189_);
return v_res_4195_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(lean_object* v_msg_4196_, lean_object* v_declHint_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___redArg(v_msg_4196_, v_declHint_4197_, v___y_4199_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6___boxed(lean_object* v_msg_4203_, lean_object* v_declHint_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_){
_start:
{
lean_object* v_res_4208_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__5_spec__6(v_msg_4203_, v_declHint_4204_, v___y_4205_, v___y_4206_);
v_res_4208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4208_, 0, _res.v0);
}
lean_dec(v___y_4206_);
lean_dec_ref(v___y_4205_);
return v_res_4208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b1_4209_, lean_object* v_ref_4210_, lean_object* v_msg_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_4210_, v_msg_4211_, v___y_4212_, v___y_4213_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b1_4217_, lean_object* v_ref_4218_, lean_object* v_msg_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_){
_start:
{
lean_object* v_res_4223_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6(v_00_u03b1_4217_, v_ref_4218_, v_msg_4219_, v___y_4220_, v___y_4221_);
v_res_4223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4223_, 0, _res.v0);
}
lean_dec(v___y_4221_);
lean_dec_ref(v___y_4220_);
lean_dec(v_ref_4218_);
return v_res_4223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8(lean_object* v_00_u03b1_4224_, lean_object* v_msg_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(v_msg_4225_, v___y_4226_, v___y_4227_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___boxed(lean_object* v_00_u03b1_4231_, lean_object* v_msg_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_){
_start:
{
lean_object* v_res_4236_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8(v_00_u03b1_4231_, v_msg_4232_, v___y_4233_, v___y_4234_);
v_res_4236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4236_, 0, _res.v0);
}
lean_dec(v___y_4234_);
lean_dec_ref(v___y_4233_);
return v_res_4236_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0(lean_object* v_a_4237_, lean_object* v_as_4238_, size_t v_i_4239_, size_t v_stop_4240_){
_start:
{
uint8_t v___x_4241_; 
v___x_4241_ = lean_usize_dec_eq(v_i_4239_, v_stop_4240_);
if (v___x_4241_ == 0)
{
lean_object* v___x_4242_; uint8_t v___x_4243_; 
v___x_4242_ = lean_array_uget_borrowed(v_as_4238_, v_i_4239_);
v___x_4243_ = lean_name_eq(v_a_4237_, v___x_4242_);
if (v___x_4243_ == 0)
{
size_t v___x_4244_; size_t v___x_4245_; 
v___x_4244_ = ((size_t)1ULL);
v___x_4245_ = lean_usize_add(v_i_4239_, v___x_4244_);
v_i_4239_ = v___x_4245_;
goto _start;
}
else
{
return v___x_4243_;
}
}
else
{
uint8_t v___x_4247_; 
v___x_4247_ = 0;
return v___x_4247_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0___boxed(lean_object* v_a_4248_, lean_object* v_as_4249_, lean_object* v_i_4250_, lean_object* v_stop_4251_){
_start:
{
size_t v_i_boxed_4252_; size_t v_stop_boxed_4253_; uint8_t v_res_4254_; lean_object* v_r_4255_; 
v_i_boxed_4252_ = lean_unbox_usize(v_i_4250_);
lean_dec(v_i_4250_);
v_stop_boxed_4253_ = lean_unbox_usize(v_stop_4251_);
lean_dec(v_stop_4251_);
v_res_4254_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0(v_a_4248_, v_as_4249_, v_i_boxed_4252_, v_stop_boxed_4253_);
lean_dec_ref(v_as_4249_);
lean_dec(v_a_4248_);
v_r_4255_ = lean_box(v_res_4254_);
return v_r_4255_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0(lean_object* v_as_4256_, lean_object* v_a_4257_){
_start:
{
lean_object* v___x_4258_; lean_object* v___x_4259_; uint8_t v___x_4260_; 
v___x_4258_ = lean_unsigned_to_nat(0u);
v___x_4259_ = lean_array_get_size(v_as_4256_);
v___x_4260_ = lean_nat_dec_lt(v___x_4258_, v___x_4259_);
if (v___x_4260_ == 0)
{
return v___x_4260_;
}
else
{
size_t v___x_4261_; size_t v___x_4262_; uint8_t v___x_4263_; 
v___x_4261_ = ((size_t)0ULL);
v___x_4262_ = lean_usize_of_nat(v___x_4259_);
v___x_4263_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0_spec__0(v_a_4257_, v_as_4256_, v___x_4261_, v___x_4262_);
return v___x_4263_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0___boxed(lean_object* v_as_4264_, lean_object* v_a_4265_){
_start:
{
uint8_t v_res_4266_; lean_object* v_r_4267_; 
v_res_4266_ = l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0(v_as_4264_, v_a_4265_);
lean_dec(v_a_4265_);
lean_dec_ref(v_as_4264_);
v_r_4267_ = lean_box(v_res_4266_);
return v_r_4267_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1(void){
_start:
{
lean_object* v___x_4269_; lean_object* v___x_4270_; 
v___x_4269_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__0));
v___x_4270_ = l_Lean_stringToMessageData(v___x_4269_);
return v___x_4270_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1(lean_object* v_cfg_4271_, lean_object* v_as_4272_, size_t v_sz_4273_, size_t v_i_4274_, lean_object* v_b_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_){
_start:
{
lean_object* v_a_4280_; uint8_t v___x_4285_; 
v___x_4285_ = lean_usize_dec_lt(v_i_4274_, v_sz_4273_);
if (v___x_4285_ == 0)
{
uint8_t v_tag_4286_; 
v_tag_4286_ = 0;
struct lean_results_1 _res = {v_b_4275_, v_tag_4286_};
return _res;
}
else
{
lean_object* v_a_4287_; lean_object* v___x_4288_; lean_object* v___y_4289_; uint8_t v___y_4290_; 
v_a_4287_ = lean_array_uget_borrowed(v_as_4272_, v_i_4274_);
v___x_4288_ = lean_box(0);
lean_inc(v_a_4287_);
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v_a_4287_, v___x_4288_, v___y_4276_, v___y_4277_);
v___y_4289_ = _res.v0;
v___y_4290_ = _res.v1;
}
if (v___y_4290_ == 0)
{
lean_object* v___y_4294_; uint8_t v___y_4295_; 
lean_inc(v___y_4289_);
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType(v_cfg_4271_, v___y_4289_, v___y_4276_, v___y_4277_);
v___y_4294_ = _res.v0;
v___y_4295_ = _res.v1;
}
if (v___y_4295_ == 0)
{
uint8_t v___x_4296_; 
v___x_4296_ = lean_unbox(v___y_4294_);
lean_dec(v___y_4294_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___y_4302_; uint8_t v___y_4303_; 
v___x_4297_ = lean_obj_once(&l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5, &l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5_once, _init_l_Lean_Elab_ConfigEval_evalExprWithElab___at___00Lean_Elab_ConfigEval_evalTermOrExprWithElab___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_elabBVDecideConfig_evalConfigItem_spec__1_spec__2___closed__5);
lean_inc(v___y_4289_);
v___x_4298_ = l_Lean_MessageData_ofName(v___y_4289_);
v___x_4299_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4299_, 0, v___x_4297_);
lean_ctor_set(v___x_4299_, 1, v___x_4298_);
v___x_4300_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___closed__1);
v___x_4301_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4301_, 0, v___x_4299_);
lean_ctor_set(v___x_4301_, 1, v___x_4300_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_a_4287_, v___x_4301_, v___y_4276_, v___y_4277_);
v___y_4302_ = _res.v0;
v___y_4303_ = _res.v1;
}
if (v___y_4303_ == 0)
{
lean_dec(v___y_4302_);
goto v___jp_4291_;
}
else
{
uint8_t v_tag_4304_; 
lean_dec(v___y_4289_);
lean_dec_ref(v_b_4275_);
v_tag_4304_ = 1;
struct lean_results_1 _res = {v___y_4302_, v_tag_4304_};
return _res;
}
}
else
{
goto v___jp_4291_;
}
}
else
{
uint8_t v_tag_4305_; 
lean_dec(v___y_4289_);
lean_dec_ref(v_b_4275_);
v_tag_4305_ = 1;
struct lean_results_1 _res = {v___y_4294_, v_tag_4305_};
return _res;
}
v___jp_4291_:
{
uint8_t v___x_4292_; 
v___x_4292_ = l_Array_contains___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__0(v_b_4275_, v___y_4289_);
if (v___x_4292_ == 0)
{
lean_object* v___x_4293_; 
v___x_4293_ = lean_array_push(v_b_4275_, v___y_4289_);
v_a_4280_ = v___x_4293_;
goto v___jp_4279_;
}
else
{
lean_dec(v___y_4289_);
v_a_4280_ = v_b_4275_;
goto v___jp_4279_;
}
}
}
else
{
uint8_t v_tag_4306_; 
lean_dec_ref(v_b_4275_);
v_tag_4306_ = 1;
struct lean_results_1 _res = {v___y_4289_, v_tag_4306_};
return _res;
}
}
v___jp_4279_:
{
size_t v___x_4281_; size_t v___x_4282_; 
v___x_4281_ = ((size_t)1ULL);
v___x_4282_ = lean_usize_add(v_i_4274_, v___x_4281_);
v_i_4274_ = v___x_4282_;
v_b_4275_ = v_a_4280_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1___boxed(lean_object* v_cfg_4307_, lean_object* v_as_4308_, lean_object* v_sz_4309_, lean_object* v_i_4310_, lean_object* v_b_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_){
_start:
{
size_t v_sz_boxed_4315_; size_t v_i_boxed_4316_; lean_object* v_res_4317_; 
v_sz_boxed_4315_ = lean_unbox_usize(v_sz_4309_);
lean_dec(v_sz_4309_);
v_i_boxed_4316_ = lean_unbox_usize(v_i_4310_);
lean_dec(v_i_4310_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1(v_cfg_4307_, v_as_4308_, v_sz_boxed_4315_, v_i_boxed_4316_, v_b_4311_, v___y_4312_, v___y_4313_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec(v___y_4313_);
lean_dec_ref(v___y_4312_);
lean_dec_ref(v_as_4308_);
lean_dec_ref(v_cfg_4307_);
return v_res_4317_;
}
}
static lean_object* _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4(void){
_start:
{
lean_object* v___x_4326_; lean_object* v___x_4327_; 
v___x_4326_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__3));
v___x_4327_ = l_Lean_stringToMessageData(v___x_4326_);
return v___x_4327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(lean_object* v_stx_4330_, lean_object* v_cfg_4331_, lean_object* v_a_4332_, lean_object* v_a_4333_){
_start:
{
if (lean_obj_tag(v_stx_4330_) == 1)
{
lean_object* v_val_4335_; lean_object* v___x_4337_; uint8_t v_isShared_4338_; uint8_t v_isSharedCheck_4358_; 
v_val_4335_ = lean_ctor_get(v_stx_4330_, 0);
v_isSharedCheck_4358_ = !lean_is_exclusive(v_stx_4330_);
if (v_isSharedCheck_4358_ == 0)
{
v___x_4337_ = v_stx_4330_;
v_isShared_4338_ = v_isSharedCheck_4358_;
goto v_resetjp_4336_;
}
else
{
lean_inc(v_val_4335_);
lean_dec(v_stx_4330_);
v___x_4337_ = lean_box(0);
v_isShared_4338_ = v_isSharedCheck_4358_;
goto v_resetjp_4336_;
}
v_resetjp_4336_:
{
lean_object* v___x_4339_; uint8_t v___x_4340_; 
v___x_4339_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__2));
lean_inc(v_val_4335_);
v___x_4340_ = l_Lean_Syntax_isOfKind(v_val_4335_, v___x_4339_);
if (v___x_4340_ == 0)
{
lean_object* v___x_4341_; lean_object* v___y_4342_; uint8_t v___y_4343_; 
lean_del_object(v___x_4337_);
v___x_4341_ = lean_obj_once(&l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4, &l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4_once, _init_l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__4);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_val_4335_, v___x_4341_, v_a_4332_, v_a_4333_);
v___y_4342_ = _res.v0;
v___y_4343_ = _res.v1;
}
lean_dec(v_val_4335_);
struct lean_results_1 _res = {v___y_4342_, v___y_4343_};
return _res;
}
else
{
lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v_ids_4346_; lean_object* v_types_4347_; lean_object* v___x_4348_; size_t v_sz_4349_; size_t v___x_4350_; lean_object* v___y_4351_; uint8_t v___y_4352_; 
v___x_4344_ = lean_unsigned_to_nat(2u);
v___x_4345_ = l_Lean_Syntax_getArg(v_val_4335_, v___x_4344_);
lean_dec(v_val_4335_);
v_ids_4346_ = l_Lean_Syntax_getArgs(v___x_4345_);
lean_dec(v___x_4345_);
v_types_4347_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___closed__5));
v___x_4348_ = l_Lean_Syntax_TSepArray_getElems___redArg(v_ids_4346_);
lean_dec_ref(v_ids_4346_);
v_sz_4349_ = lean_array_size(v___x_4348_);
v___x_4350_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Tactic_BVDecide_elabBVDecideTypes_spec__1(v_cfg_4331_, v___x_4348_, v_sz_4349_, v___x_4350_, v_types_4347_, v_a_4332_, v_a_4333_);
v___y_4351_ = _res.v0;
v___y_4352_ = _res.v1;
}
lean_dec_ref(v___x_4348_);
if (v___y_4352_ == 0)
{
lean_object* v___x_4354_; 
if (v_isShared_4338_ == 0)
{
lean_ctor_set(v___x_4337_, 0, v___y_4351_);
v___x_4354_ = v___x_4337_;
goto v_reusejp_4353_;
}
else
{
lean_object* v_reuseFailAlloc_4356_; 
v_reuseFailAlloc_4356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4356_, 0, v___y_4351_);
v___x_4354_ = v_reuseFailAlloc_4356_;
goto v_reusejp_4353_;
}
v_reusejp_4353_:
{
uint8_t v_tag_4355_; 
v_tag_4355_ = 0;
struct lean_results_1 _res = {v___x_4354_, v_tag_4355_};
return _res;
}
}
else
{
uint8_t v_tag_4357_; 
lean_del_object(v___x_4337_);
v_tag_4357_ = 1;
struct lean_results_1 _res = {v___y_4351_, v_tag_4357_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4359_; uint8_t v_tag_4360_; 
lean_dec(v_stx_4330_);
v___x_4359_ = lean_box(0);
v_tag_4360_ = 0;
struct lean_results_1 _res = {v___x_4359_, v_tag_4360_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes___boxed(lean_object* v_stx_4361_, lean_object* v_cfg_4362_, lean_object* v_a_4363_, lean_object* v_a_4364_, lean_object* v_a_4365_){
_start:
{
lean_object* v_res_4366_; 
{
struct lean_results_1 _res = l_Lean_Meta_Tactic_BVDecide_elabBVDecideTypes(v_stx_4361_, v_cfg_4362_, v_a_4363_, v_a_4364_);
v_res_4366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4366_, 0, _res.v0);
}
lean_dec(v_a_4364_);
lean_dec_ref(v_a_4363_);
lean_dec_ref(v_cfg_4362_);
return v_res_4366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4379_; lean_object* v___x_4380_; lean_object* v___x_4381_; 
v___x_4379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_));
v___x_4380_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_));
v___x_4381_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__4_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_));
return l_Lean_Meta_Sym_Simp_registerSymSimpAttr(v___x_4379_, v___x_4380_, v___x_4381_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2____boxed(lean_object* v_a_4384_){
_start:
{
lean_object* v_res_4385_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2_();
v_res_4385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4385_, 0, _res.v0);
}
return v_res_4385_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; 
v___x_4403_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName));
v___x_4404_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_));
v___x_4405_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_));
return l_Lean_Meta_Sym_Simp_registerSymSimpAttr(v___x_4403_, v___x_4404_, v___x_4405_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2____boxed(lean_object* v_a_4408_){
_start:
{
lean_object* v_res_4409_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2_();
v_res_4409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4409_, 0, _res.v0);
}
return v_res_4409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4419_; lean_object* v___x_4420_; lean_object* v___x_4421_; 
v___x_4419_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName));
v___x_4420_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_));
v___x_4421_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_));
return l_Lean_Meta_registerSimpAttr(v___x_4419_, v___x_4420_, v___x_4421_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2____boxed(lean_object* v_a_4424_){
_start:
{
lean_object* v_res_4425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2_();
v_res_4425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4425_, 0, _res.v0);
}
return v_res_4425_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(lean_object* v_e_4426_){
_start:
{
if (lean_ptr_tag(v_e_4426_) == 0)
{
lean_object* v_a_4428_; lean_object* v___x_4429_; uint8_t v_tag_4430_; 
v_a_4428_ = lean_ctor_get(v_e_4426_, 0);
lean_inc(v_a_4428_);
lean_dec_ref_known(v_e_4426_, 1);
v___x_4429_ = lean_mk_io_user_error(v_a_4428_);
v_tag_4430_ = 1;
struct lean_results_1 _res = {v___x_4429_, v_tag_4430_};
return _res;
}
else
{
lean_object* v_a_4431_; uint8_t v_tag_4432_; 
v_a_4431_ = lean_ctor_get(v_e_4426_, 0);
lean_inc(v_a_4431_);
lean_dec_ref_known(v_e_4426_, 1);
v_tag_4432_ = 0;
struct lean_results_1 _res = {v_a_4431_, v_tag_4432_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_e_4433_, lean_object* v_a_4434_){
_start:
{
lean_object* v_res_4435_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(v_e_4433_);
v_res_4435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4435_, 0, _res.v0);
}
return v_res_4435_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_4436_, lean_object* v_e_4437_){
_start:
{
return l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(v_e_4437_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_4441_, lean_object* v_e_4442_, lean_object* v_a_4443_){
_start:
{
lean_object* v_res_4444_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0(v_00_u03b1_4441_, v_e_4442_);
v_res_4444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4444_, 0, _res.v0);
}
return v_res_4444_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object* v_declName_4445_, lean_object* v_stx_4446_, uint8_t v_attrKind_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_){
_start:
{
lean_object* v___x_4451_; lean_object* v_env_4452_; lean_object* v_ref_4453_; lean_object* v___x_4454_; lean_object* v___x_4455_; lean_object* v___y_4456_; uint8_t v___y_4457_; 
v___x_4451_ = lean_st_ref_get(v___y_4449_);
v_env_4452_ = lean_ctor_get(v___x_4451_, 0);
lean_inc_ref(v_env_4452_);
lean_dec(v___x_4451_);
v_ref_4453_ = lean_ctor_get(v___y_4448_, 2);
v___x_4454_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecName));
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_env_4452_, v___x_4454_);
v___x_4455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4455_, 0, _res.v0);
}
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(v___x_4455_);
v___y_4456_ = _res.v0;
v___y_4457_ = _res.v1;
}
if (v___y_4457_ == 0)
{
lean_object* v_add_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; 
v_add_4458_ = lean_ctor_get(v___y_4456_, 1);
lean_inc_ref(v_add_4458_);
lean_dec(v___y_4456_);
v___x_4459_ = lean_box(v_attrKind_4447_);
lean_inc(v___y_4449_);
lean_inc_ref(v___y_4448_);
lean_inc(v_stx_4446_);
lean_inc(v_declName_4445_);
v___x_4460_ = lean_apply_6(v_add_4458_, v_declName_4445_, v_stx_4446_, v___x_4459_, v___y_4448_, v___y_4449_, lean_box(0));
if (lean_ptr_tag(v___x_4460_) == 0)
{
lean_object* v___x_4462_; uint8_t v_isShared_4463_; uint8_t v_isSharedCheck_4478_; 
v_isSharedCheck_4478_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4478_ == 0)
{
lean_object* v_unused_4479_; 
v_unused_4479_ = lean_ctor_get(v___x_4460_, 0);
lean_dec(v_unused_4479_);
v___x_4462_ = v___x_4460_;
v_isShared_4463_ = v_isSharedCheck_4478_;
goto v_resetjp_4461_;
}
else
{
lean_dec(v___x_4460_);
v___x_4462_ = lean_box(0);
v_isShared_4463_ = v_isSharedCheck_4478_;
goto v_resetjp_4461_;
}
v_resetjp_4461_:
{
lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___y_4466_; uint8_t v___y_4467_; 
v___x_4464_ = ((lean_object*)(l_Lean_Meta_Tactic_BVDecide_symIntToBitVecName));
{
struct lean_results_1 _res = l_Lean_getAttributeImpl(v_env_4452_, v___x_4464_);
v___x_4465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4465_, 0, _res.v0);
}
lean_dec_ref(v_env_4452_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00__private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__spec__0___redArg(v___x_4465_);
v___y_4466_ = _res.v0;
v___y_4467_ = _res.v1;
}
if (v___y_4467_ == 0)
{
lean_object* v_add_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; 
lean_del_object(v___x_4462_);
v_add_4468_ = lean_ctor_get(v___y_4466_, 1);
lean_inc_ref(v_add_4468_);
lean_dec(v___y_4466_);
v___x_4469_ = lean_box(v_attrKind_4447_);
lean_inc(v___y_4449_);
lean_inc_ref(v___y_4448_);
v___x_4470_ = lean_apply_6(v_add_4468_, v_declName_4445_, v_stx_4446_, v___x_4469_, v___y_4448_, v___y_4449_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4470_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4470_);
lean_dec_ref(v___x_4470_);
return _res;
}
else
{
lean_object* v___x_4471_; lean_object* v___x_4473_; 
lean_dec(v_stx_4446_);
lean_dec(v_declName_4445_);
v___x_4471_ = lean_io_error_to_string(v___y_4466_);
if (v_isShared_4463_ == 0)
{
lean_ctor_set_tag(v___x_4462_, 3);
lean_ctor_set(v___x_4462_, 0, v___x_4471_);
v___x_4473_ = v___x_4462_;
goto v_reusejp_4472_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v___x_4471_);
v___x_4473_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4472_;
}
v_reusejp_4472_:
{
lean_object* v___x_4474_; lean_object* v___x_4475_; uint8_t v_tag_4476_; 
v___x_4474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4474_, 0, v___x_4473_);
lean_inc(v_ref_4453_);
v___x_4475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4475_, 0, v_ref_4453_);
lean_ctor_set(v___x_4475_, 1, v___x_4474_);
v_tag_4476_ = 1;
struct lean_results_1 _res = {v___x_4475_, v_tag_4476_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_4452_);
lean_dec(v_stx_4446_);
lean_dec(v_declName_4445_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4460_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4460_);
lean_dec_ref(v___x_4460_);
return _res;
}
}
else
{
lean_object* v___x_4480_; lean_object* v___x_4481_; lean_object* v___x_4482_; lean_object* v___x_4483_; uint8_t v_tag_4484_; 
lean_dec_ref(v_env_4452_);
lean_dec(v_stx_4446_);
lean_dec(v_declName_4445_);
v___x_4480_ = lean_io_error_to_string(v___y_4456_);
v___x_4481_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4481_, 0, v___x_4480_);
v___x_4482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4482_, 0, v___x_4481_);
lean_inc(v_ref_4453_);
v___x_4483_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4483_, 0, v_ref_4453_);
lean_ctor_set(v___x_4483_, 1, v___x_4482_);
v_tag_4484_ = 1;
struct lean_results_1 _res = {v___x_4483_, v_tag_4484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object* v_declName_4485_, lean_object* v_stx_4486_, lean_object* v_attrKind_4487_, lean_object* v___y_4488_, lean_object* v___y_4489_, lean_object* v___y_4490_){
_start:
{
uint8_t v_attrKind_boxed_4491_; lean_object* v_res_4492_; 
v_attrKind_boxed_4491_ = lean_unbox(v_attrKind_4487_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(v_declName_4485_, v_stx_4486_, v_attrKind_boxed_4491_, v___y_4488_, v___y_4489_);
v_res_4492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4492_, 0, _res.v0);
}
lean_dec(v___y_4489_);
lean_dec_ref(v___y_4488_);
return v_res_4492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object* v_stx_4495_){
_start:
{
lean_object* v___x_4496_; 
v___x_4496_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_));
return v___x_4496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object* v_stx_4497_){
_start:
{
lean_object* v_res_4498_; 
v_res_4498_ = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(v_stx_4497_);
lean_dec(v_stx_4497_);
return v_res_4498_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4500_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__0_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_));
v___x_4501_ = l_Lean_stringToMessageData(v___x_4500_);
return v___x_4501_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_4503_; lean_object* v___x_4504_; 
v___x_4503_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_));
v___x_4504_ = l_Lean_stringToMessageData(v___x_4503_);
return v___x_4504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(lean_object* v___x_4505_, lean_object* v_decl_4506_, lean_object* v___y_4507_, lean_object* v___y_4508_){
_start:
{
lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; lean_object* v___x_4513_; lean_object* v___x_4514_; 
v___x_4510_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__1_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_);
v___x_4511_ = l_Lean_MessageData_ofName(v___x_4505_);
v___x_4512_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4512_, 0, v___x_4510_);
lean_ctor_set(v___x_4512_, 1, v___x_4511_);
v___x_4513_ = lean_obj_once(&l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2___closed__3_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_);
v___x_4514_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4514_, 0, v___x_4512_);
lean_ctor_set(v___x_4514_, 1, v___x_4513_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_Tactic_BVDecide_isPotentialTypeAnalysisType_spec__0_spec__0_spec__1_spec__3_spec__6_spec__8___redArg(v___x_4514_, v___y_4507_, v___y_4508_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object* v___x_4517_, lean_object* v_decl_4518_, lean_object* v___y_4519_, lean_object* v___y_4520_, lean_object* v___y_4521_){
_start:
{
lean_object* v_res_4522_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___lam__2_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(v___x_4517_, v_decl_4518_, v___y_4519_, v___y_4520_);
v_res_4522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4522_, 0, _res.v0);
}
lean_dec(v___y_4520_);
lean_dec_ref(v___y_4519_);
lean_dec(v_decl_4518_);
return v_res_4522_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_4554_; 
v___x_4554_ = ((lean_object*)(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn___closed__11_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_));
return l_Lean_registerBuiltinAttribute(v___x_4554_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_object* v_a_4557_){
_start:
{
lean_object* v_res_4558_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2_();
v_res_4558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4558_, 0, _res.v0);
}
return v_res_4558_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* runtime_initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Attr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_921759773____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3575118154____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1024257597____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_3389790427____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1687302974____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1794396972____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_BVDecide_sat_solver = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_sat_solver);
lean_dec_ref(res);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermEprSymBreak);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalTermSolverMode);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprSymBreak);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprSolverMode);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprBVDecideConfig);
l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig = _init_l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig();
lean_mark_persistent(l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_instEvalExprEprConfig);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_1523930783____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_980589113____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_BVDecide_symIntToBitVecExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_symIntToBitVecExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_2280756816____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Tactic_BVDecide_metaIntToBitVecExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_BVDecide_Attr_0__Lean_Meta_Tactic_BVDecide_initFn_00___x40_Lean_Meta_Tactic_BVDecide_Attr_846454893____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp(uint8_t builtin);
lean_object* initialize_Std_Tactic_BVDecide_Syntax(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Theorems(uint8_t builtin);
lean_object* initialize_Lean_Elab_ConfigEval(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Attr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_BVDecide_Attr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Tactic_BVDecide_Syntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Theorems(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_ConfigEval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_BVDecide_Attr(builtin);
}
#ifdef __cplusplus
}
#endif
