// Lean compiler output
// Module: Lean.Elab.ConfigEval.Instances
// Imports: public import Lean.Elab.ConfigEval.Basic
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
lean_object* l_Lean_Expr_nat_x3f(lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
extern lean_object* l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_addTermInfo_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(lean_object*);
uint8_t l_Lean_Syntax_matchesIdent(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_TSyntax_getNat(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_Expr_int_x3f(lean_object*);
lean_object* lean_int_neg_succ_of_nat(lean_object*);
lean_object* lean_array_to_list(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_unzip___redArg(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_name_x3f(lean_object*);
lean_object* l_Lean_mkStrLit(lean_object*);
lean_object* l_Lean_TSyntax_getString(lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_Syntax_isNameLit_x3f(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__4_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__7_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__7_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__4_value),LEAN_SCALAR_PTR_LITERAL(235, 97, 249, 134, 197, 220, 12, 91)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__10 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__10_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__7_value),LEAN_SCALAR_PTR_LITERAL(160, 214, 196, 140, 104, 187, 164, 111)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__11_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "dotIdent"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__15 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__15_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value_aux_2),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__15_value),LEAN_SCALAR_PTR_LITERAL(173, 139, 76, 218, 89, 59, 213, 196)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "num"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__4_value),LEAN_SCALAR_PTR_LITERAL(227, 68, 22, 222, 47, 51, 204, 84)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_ConfigEval_EvalTerm_evalIntStx_spec__0(lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__5_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__6_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__6_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__11_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__11_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "term-_"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__14 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__14_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(77, 127, 37, 42, 155, 196, 209, 131)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__15 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "String"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 130, 56, 8, 41, 104, 134, 43)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "str"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__4_value),LEAN_SCALAR_PTR_LITERAL(255, 188, 142, 1, 190, 33, 34, 128)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__12_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__13_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__19_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__19_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__20_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__22 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__22_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__24 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__24_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__26 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__26_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__27 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__27_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__28 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__28_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__29 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__29_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "doubleQuotedName"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "quotedName"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__4_value),LEAN_SCALAR_PTR_LITERAL(217, 120, 158, 75, 195, 162, 2, 130)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "some"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Option"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(73, 239, 30, 105, 8, 60, 178, 241)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__4_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value_aux_2),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 202, 7, 33, 103, 74, 114, 212)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(149, 114, 34, 228, 75, 195, 143, 131)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3(uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "List"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cons"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(98, 170, 59, 223, 79, 132, 139, 119)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term[_]"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(86, 147, 168, 74, 195, 98, 232, 161)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "nil"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(90, 150, 134, 113, 145, 38, 173, 251)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6;
static const lean_array_object l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalListStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Array"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toArray"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "term#[_,]"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(69, 119, 178, 128, 145, 112, 206, 247)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Prod"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "tuple"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value_aux_2),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(191, 24, 88, 245, 200, 250, 27, 217)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value_aux_2),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__9_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__10 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(121, 119, 164, 206, 221, 118, 48, 212)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(117, 121, 37, 123, 104, 28, 189, 89)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__5(lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__0_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__2, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__1_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__3, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__2_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__4, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__3 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__3_value;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__5, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__4 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__4_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "DataValue"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofBool"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__6 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__6_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__6_value),LEAN_SCALAR_PTR_LITERAL(251, 23, 12, 160, 15, 148, 79, 170)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__8 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__8_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__8_value),LEAN_SCALAR_PTR_LITERAL(231, 117, 125, 112, 51, 55, 57, 204)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofInt"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__10 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__10_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__10_value),LEAN_SCALAR_PTR_LITERAL(213, 162, 111, 148, 162, 163, 105, 18)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ofString"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__12 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__12_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(218, 187, 198, 144, 107, 222, 189, 173)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ofName"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__14 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__14_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__14_value),LEAN_SCALAR_PTR_LITERAL(99, 144, 20, 164, 82, 146, 48, 233)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instBool;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instNat;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instInt;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instString;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instName;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instArray(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instProd___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instProd(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__5_value),LEAN_SCALAR_PTR_LITERAL(118, 132, 69, 23, 118, 186, 30, 188)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instDataValue;
static lean_once_cell_t l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__0_value;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nof type `"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__1_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4;
static const lean_string_object l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__5 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__5_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__0 = (const lean_object*)&l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "negSucc"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 236, 205, 0, 179, 53, 99, 201)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__8_value),LEAN_SCALAR_PTR_LITERAL(192, 66, 133, 102, 95, 170, 134, 92)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(95, 234, 177, 188, 3, 226, 91, 252)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(89, 148, 40, 55, 221, 242, 231, 67)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Could not evaluate the expression"};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 46, 193, 1, 46, 43, 107, 121)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(125, 112, 129, 141, 33, 112, 200, 209)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 188, 225, 225, 165, 5, 251, 132)}};
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(225, 54, 189, 64, 249, 49, 198, 116)}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instBool;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instNat;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instInt;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instString;
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__0_value;
static lean_once_cell_t l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instName;
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instOption___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instOption(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instArray___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instArray(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__0 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__0_value;
static const lean_ctor_object l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__1 = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instDataValue = (const lean_object*)&l_Lean_Elab_ConfigEval_EvalExpr_instDataValue___closed__1_value;
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___boxed(lean_object* v_00_u03b1_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0(v_00_u03b1_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
return v_res_27_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_box(0);
v___x_32_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__1));
v___x_33_ = l_Lean_mkConst(v___x_32_, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_34_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2);
v___x_35_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_35_, 0, v___x_34_);
return v___x_35_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6(void){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = lean_box(0);
v___x_41_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5));
v___x_42_ = l_Lean_mkConst(v___x_41_, v___x_40_);
return v___x_42_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9(void){
_start:
{
lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_box(0);
v___x_48_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8));
v___x_49_ = l_Lean_mkConst(v___x_48_, v___x_47_);
return v___x_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx(lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v___x_71_; uint8_t v___y_73_; lean_object* v___y_74_; uint8_t v_a_89_; uint8_t v_a_94_; lean_object* v___y_97_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v_id_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_71_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3);
lean_inc(v_a_63_);
v___x_100_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_a_63_);
v___x_101_ = l_Lean_Syntax_getId(v___x_100_);
v_id_102_ = l_Lean_Name_eraseMacroScopes(v___x_101_);
lean_dec(v___x_101_);
v___x_103_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__10));
v___x_104_ = lean_name_eq(v_id_102_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5));
v___x_106_ = lean_name_eq(v_id_102_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_107_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__11));
v___x_108_ = lean_name_eq(v_id_102_, v___x_107_);
if (v___x_108_ == 0)
{
lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_109_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8));
v___x_110_ = lean_name_eq(v_id_102_, v___x_109_);
lean_dec(v_id_102_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16));
lean_inc(v___x_100_);
v___x_112_ = l_Lean_Syntax_isOfKind(v___x_100_, v___x_111_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
lean_dec(v___x_100_);
lean_dec(v_a_63_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_113_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_113_, 0, _res.v0);
}
v___y_97_ = v___x_113_;
goto v___jp_96_;
}
else
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_114_ = lean_unsigned_to_nat(1u);
v___x_115_ = l_Lean_Syntax_getArg(v___x_100_, v___x_114_);
lean_dec(v___x_100_);
v___x_116_ = l_Lean_Syntax_matchesIdent(v___x_115_, v___x_103_);
if (v___x_116_ == 0)
{
uint8_t v___x_117_; 
v___x_117_ = l_Lean_Syntax_matchesIdent(v___x_115_, v___x_107_);
lean_dec(v___x_115_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; 
lean_dec(v_a_63_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_118_, 0, _res.v0);
}
v___y_97_ = v___x_118_;
goto v___jp_96_;
}
else
{
v_a_94_ = v___x_116_;
goto v___jp_93_;
}
}
else
{
lean_dec(v___x_115_);
v_a_89_ = v___x_116_;
goto v___jp_88_;
}
}
}
else
{
lean_dec(v___x_100_);
v_a_94_ = v___x_106_;
goto v___jp_93_;
}
}
else
{
lean_dec(v_id_102_);
lean_dec(v___x_100_);
v_a_94_ = v___x_106_;
goto v___jp_93_;
}
}
else
{
lean_dec(v_id_102_);
lean_dec(v___x_100_);
goto v___jp_91_;
}
}
else
{
lean_dec(v_id_102_);
lean_dec(v___x_100_);
goto v___jp_91_;
}
v___jp_72_:
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v_infoState_78_; uint8_t v_enabled_79_; 
v___x_75_ = lean_box(v___y_73_);
lean_inc_ref(v___y_74_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_75_);
lean_ctor_set(v___x_76_, 1, v___y_74_);
v___x_77_ = lean_st_ref_get(v_a_69_);
v_infoState_78_ = lean_ctor_get(v___x_77_, 8);
lean_inc_ref(v_infoState_78_);
lean_dec(v___x_77_);
v_enabled_79_ = lean_ctor_get_uint8(v_infoState_78_, sizeof(void*)*3);
lean_dec_ref(v_infoState_78_);
if (v_enabled_79_ == 0)
{
uint8_t v_tag_80_; 
lean_dec(v_a_63_);
v_tag_80_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_80_};
return _res;
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; uint8_t v___x_83_; lean_object* v___y_84_; uint8_t v___y_85_; 
v___x_81_ = lean_box(0);
v___x_82_ = lean_box(0);
v___x_83_ = 0;
lean_inc_ref(v___y_74_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_a_63_, v___y_74_, v___x_71_, v___x_81_, v___x_82_, v___x_83_, v___x_83_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
uint8_t v_tag_86_; 
lean_dec(v___y_84_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_76_, v_tag_86_};
return _res;
}
else
{
uint8_t v_tag_87_; 
lean_dec_ref_known(v___x_76_, 2);
v_tag_87_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_87_};
return _res;
}
}
}
v___jp_88_:
{
lean_object* v___x_90_; 
v___x_90_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__6);
v___y_73_ = v_a_89_;
v___y_74_ = v___x_90_;
goto v___jp_72_;
}
v___jp_91_:
{
uint8_t v___x_92_; 
v___x_92_ = 1;
v_a_89_ = v___x_92_;
goto v___jp_88_;
}
v___jp_93_:
{
lean_object* v___x_95_; 
v___x_95_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__9);
v___y_73_ = v_a_94_;
v___y_74_ = v___x_95_;
goto v___jp_72_;
}
v___jp_96_:
{
lean_object* v_a_98_; uint8_t v_tag_99_; 
v_a_98_ = lean_ctor_get(v___y_97_, 0);
lean_inc(v_a_98_);
lean_dec_ref(v___y_97_);
v_tag_99_ = 1;
struct lean_results_1 _res = {v_a_98_, v_tag_99_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___boxed(lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx(v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
return v_res_127_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2(void){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_131_ = lean_box(0);
v___x_132_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__1));
v___x_133_ = l_Lean_mkConst(v___x_132_, v___x_131_);
return v___x_133_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3(void){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2);
v___x_135_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
return v___x_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v___x_147_; lean_object* v_a_149_; lean_object* v_n_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_147_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3);
lean_inc(v_a_139_);
v_n_163_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_a_139_);
v___x_164_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__5));
lean_inc(v_n_163_);
v___x_165_ = l_Lean_Syntax_isOfKind(v_n_163_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___y_166_; uint8_t v___y_167_; uint8_t v_tag_168_; 
lean_dec(v_n_163_);
lean_dec(v_a_139_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
v_tag_168_ = 1;
struct lean_results_1 _res = {v___y_166_, v_tag_168_};
return _res;
}
else
{
lean_object* v___x_169_; 
v___x_169_ = l_Lean_TSyntax_getNat(v_n_163_);
lean_dec(v_n_163_);
v_a_149_ = v___x_169_;
goto v___jp_148_;
}
v___jp_148_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v_infoState_153_; uint8_t v_enabled_154_; 
lean_inc(v_a_149_);
v___x_150_ = l_Lean_mkNatLit(v_a_149_);
lean_inc_ref(v___x_150_);
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v_a_149_);
lean_ctor_set(v___x_151_, 1, v___x_150_);
v___x_152_ = lean_st_ref_get(v_a_145_);
v_infoState_153_ = lean_ctor_get(v___x_152_, 8);
lean_inc_ref(v_infoState_153_);
lean_dec(v___x_152_);
v_enabled_154_ = lean_ctor_get_uint8(v_infoState_153_, sizeof(void*)*3);
lean_dec_ref(v_infoState_153_);
if (v_enabled_154_ == 0)
{
uint8_t v_tag_155_; 
lean_dec_ref(v___x_150_);
lean_dec(v_a_139_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_155_};
return _res;
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; uint8_t v___x_158_; lean_object* v___y_159_; uint8_t v___y_160_; 
v___x_156_ = lean_box(0);
v___x_157_ = lean_box(0);
v___x_158_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_a_139_, v___x_150_, v___x_147_, v___x_156_, v___x_157_, v___x_158_, v___x_158_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
if (v___y_160_ == 0)
{
uint8_t v_tag_161_; 
lean_dec(v___y_159_);
v_tag_161_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_161_};
return _res;
}
else
{
uint8_t v_tag_162_; 
lean_dec_ref_known(v___x_151_, 2);
v_tag_162_ = 1;
struct lean_results_1 _res = {v___y_159_, v_tag_162_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___boxed(lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
return v_res_178_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Elab_ConfigEval_EvalTerm_evalIntStx_spec__0(lean_object* v_a_179_){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_nat_to_int(v_a_179_);
return v___x_180_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_box(0);
v___x_185_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__1));
v___x_186_ = l_Lean_Expr_const___override(v___x_185_, v___x_184_);
return v___x_186_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3(void){
_start:
{
lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_187_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2);
v___x_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_188_, 0, v___x_187_);
return v___x_188_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = lean_unsigned_to_nat(0u);
v___x_190_ = lean_nat_to_int(v___x_189_);
return v___x_190_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8(void){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = l_Lean_Level_ofNat(v___x_196_);
return v___x_197_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_198_ = lean_box(0);
v___x_199_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8);
v___x_200_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v___x_198_);
return v___x_200_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_202_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__7));
v___x_203_ = l_Lean_Expr_const___override(v___x_202_, v___x_201_);
return v___x_203_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13(void){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_208_ = lean_box(0);
v___x_209_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__12));
v___x_210_ = l_Lean_Expr_const___override(v___x_209_, v___x_208_);
return v___x_210_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx(lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___y_225_; lean_object* v___y_226_; lean_object* v_a_240_; lean_object* v___y_252_; lean_object* v_n_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_222_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2);
v___x_223_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3);
lean_inc(v_a_214_);
v_n_255_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_a_214_);
v___x_256_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__5));
lean_inc(v_n_255_);
v___x_257_ = l_Lean_Syntax_isOfKind(v_n_255_, v___x_256_);
if (v___x_257_ == 0)
{
lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__15));
lean_inc(v_n_255_);
v___x_259_ = l_Lean_Syntax_isOfKind(v_n_255_, v___x_258_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
lean_dec(v_n_255_);
lean_dec(v_a_214_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_260_, 0, _res.v0);
}
v___y_252_ = v___x_260_;
goto v___jp_251_;
}
else
{
lean_object* v___x_261_; lean_object* v_n_262_; uint8_t v___x_263_; 
v___x_261_ = lean_unsigned_to_nat(1u);
v_n_262_ = l_Lean_Syntax_getArg(v_n_255_, v___x_261_);
lean_dec(v_n_255_);
lean_inc(v_n_262_);
v___x_263_ = l_Lean_Syntax_isOfKind(v_n_262_, v___x_256_);
if (v___x_263_ == 0)
{
lean_object* v___x_264_; 
lean_dec(v_n_262_);
lean_dec(v_a_214_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_264_, 0, _res.v0);
}
v___y_252_ = v___x_264_;
goto v___jp_251_;
}
else
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_265_ = l_Lean_TSyntax_getNat(v_n_262_);
lean_dec(v_n_262_);
v___x_266_ = lean_nat_to_int(v___x_265_);
v___x_267_ = lean_int_neg(v___x_266_);
lean_dec(v___x_266_);
v_a_240_ = v___x_267_;
goto v___jp_239_;
}
}
}
else
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = l_Lean_TSyntax_getNat(v_n_255_);
lean_dec(v_n_255_);
v___x_269_ = lean_nat_to_int(v___x_268_);
v_a_240_ = v___x_269_;
goto v___jp_239_;
}
v___jp_224_:
{
lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v_infoState_229_; uint8_t v_enabled_230_; 
lean_inc_ref(v___y_226_);
v___x_227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_227_, 0, v___y_225_);
lean_ctor_set(v___x_227_, 1, v___y_226_);
v___x_228_ = lean_st_ref_get(v_a_220_);
v_infoState_229_ = lean_ctor_get(v___x_228_, 8);
lean_inc_ref(v_infoState_229_);
lean_dec(v___x_228_);
v_enabled_230_ = lean_ctor_get_uint8(v_infoState_229_, sizeof(void*)*3);
lean_dec_ref(v_infoState_229_);
if (v_enabled_230_ == 0)
{
uint8_t v_tag_231_; 
lean_dec_ref(v___y_226_);
lean_dec(v_a_214_);
v_tag_231_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_231_};
return _res;
}
else
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; lean_object* v___y_235_; uint8_t v___y_236_; 
v___x_232_ = lean_box(0);
v___x_233_ = lean_box(0);
v___x_234_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_a_214_, v___y_226_, v___x_223_, v___x_232_, v___x_233_, v___x_234_, v___x_234_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_);
v___y_235_ = _res.v0;
v___y_236_ = _res.v1;
}
if (v___y_236_ == 0)
{
uint8_t v_tag_237_; 
lean_dec(v___y_235_);
v_tag_237_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_237_};
return _res;
}
else
{
uint8_t v_tag_238_; 
lean_dec_ref_known(v___x_227_, 2);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___y_235_, v_tag_238_};
return _res;
}
}
}
v___jp_239_:
{
lean_object* v___x_241_; uint8_t v___x_242_; 
v___x_241_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__4);
v___x_242_ = lean_int_dec_le(v___x_241_, v_a_240_);
if (v___x_242_ == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_243_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__10);
v___x_244_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__13);
v___x_245_ = lean_int_neg(v_a_240_);
v___x_246_ = l_Int_toNat(v___x_245_);
lean_dec(v___x_245_);
v___x_247_ = l_Lean_instToExprInt_mkNat(v___x_246_);
v___x_248_ = l_Lean_mkApp3(v___x_243_, v___x_222_, v___x_244_, v___x_247_);
v___y_225_ = v_a_240_;
v___y_226_ = v___x_248_;
goto v___jp_224_;
}
else
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = l_Int_toNat(v_a_240_);
v___x_250_ = l_Lean_instToExprInt_mkNat(v___x_249_);
v___y_225_ = v_a_240_;
v___y_226_ = v___x_250_;
goto v___jp_224_;
}
}
v___jp_251_:
{
lean_object* v_a_253_; uint8_t v_tag_254_; 
v_a_253_ = lean_ctor_get(v___y_252_, 0);
lean_inc(v_a_253_);
lean_dec_ref(v___y_252_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v_a_253_, v_tag_254_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___boxed(lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
lean_object* v_res_278_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx(v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
v_res_278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_278_, 0, _res.v0);
}
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
return v_res_278_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2(void){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_282_ = lean_box(0);
v___x_283_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__1));
v___x_284_ = l_Lean_mkConst(v___x_283_, v___x_282_);
return v___x_284_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3(void){
_start:
{
lean_object* v___x_285_; lean_object* v___x_286_; 
v___x_285_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2);
v___x_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
return v___x_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx(lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___x_298_; lean_object* v_a_300_; lean_object* v_s_314_; lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_298_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3);
lean_inc(v_a_290_);
v_s_314_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_a_290_);
v___x_315_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__5));
lean_inc(v_s_314_);
v___x_316_ = l_Lean_Syntax_isOfKind(v_s_314_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___y_317_; uint8_t v___y_318_; uint8_t v_tag_319_; 
lean_dec(v_s_314_);
lean_dec(v_a_290_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___y_317_ = _res.v0;
v___y_318_ = _res.v1;
}
v_tag_319_ = 1;
struct lean_results_1 _res = {v___y_317_, v_tag_319_};
return _res;
}
else
{
lean_object* v___x_320_; 
v___x_320_ = l_Lean_TSyntax_getString(v_s_314_);
lean_dec(v_s_314_);
v_a_300_ = v___x_320_;
goto v___jp_299_;
}
v___jp_299_:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v_infoState_304_; uint8_t v_enabled_305_; 
lean_inc_ref(v_a_300_);
v___x_301_ = l_Lean_mkStrLit(v_a_300_);
lean_inc_ref(v___x_301_);
v___x_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_302_, 0, v_a_300_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
v___x_303_ = lean_st_ref_get(v_a_296_);
v_infoState_304_ = lean_ctor_get(v___x_303_, 8);
lean_inc_ref(v_infoState_304_);
lean_dec(v___x_303_);
v_enabled_305_ = lean_ctor_get_uint8(v_infoState_304_, sizeof(void*)*3);
lean_dec_ref(v_infoState_304_);
if (v_enabled_305_ == 0)
{
uint8_t v_tag_306_; 
lean_dec_ref(v___x_301_);
lean_dec(v_a_290_);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_306_};
return _res;
}
else
{
lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v___x_307_ = lean_box(0);
v___x_308_ = lean_box(0);
v___x_309_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_a_290_, v___x_301_, v___x_298_, v___x_307_, v___x_308_, v___x_309_, v___x_309_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
uint8_t v_tag_312_; 
lean_dec(v___y_310_);
v_tag_312_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_312_};
return _res;
}
else
{
uint8_t v_tag_313_; 
lean_dec_ref_known(v___x_302_, 2);
v_tag_313_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_313_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___boxed(lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx(v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
return v_res_329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8(lean_object* v_msgData_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v___x_336_; lean_object* v_env_337_; uint8_t v___x_338_; lean_object* v_env_339_; lean_object* v___x_340_; lean_object* v_toCold_341_; lean_object* v_mctx_342_; lean_object* v_lctx_343_; lean_object* v_options_344_; lean_object* v___x_345_; lean_object* v___x_346_; uint8_t v_tag_347_; 
v___x_336_ = lean_st_ref_get(v___y_334_);
v_env_337_ = lean_ctor_get(v___x_336_, 0);
lean_inc_ref(v_env_337_);
lean_dec(v___x_336_);
v___x_338_ = 0;
v_env_339_ = l_Lean_Environment_setRecordingDeps(v_env_337_, v___x_338_);
v___x_340_ = lean_st_ref_get(v___y_332_);
v_toCold_341_ = lean_ctor_get(v___y_333_, 0);
v_mctx_342_ = lean_ctor_get(v___x_340_, 0);
lean_inc_ref(v_mctx_342_);
lean_dec(v___x_340_);
v_lctx_343_ = lean_ctor_get(v___y_331_, 2);
v_options_344_ = lean_ctor_get(v_toCold_341_, 2);
lean_inc_ref(v_options_344_);
lean_inc_ref(v_lctx_343_);
v___x_345_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_345_, 0, v_env_339_);
lean_ctor_set(v___x_345_, 1, v_mctx_342_);
lean_ctor_set(v___x_345_, 2, v_lctx_343_);
lean_ctor_set(v___x_345_, 3, v_options_344_);
v___x_346_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_345_);
lean_ctor_set(v___x_346_, 1, v_msgData_330_);
v_tag_347_ = 0;
struct lean_results_1 _res = {v___x_346_, v_tag_347_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8___boxed(lean_object* v_msgData_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8(v_msgData_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v_res_354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_354_, 0, _res.v0);
}
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
return v_res_354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg(lean_object* v_cls_358_, lean_object* v_msg_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
lean_object* v_ref_365_; lean_object* v___y_366_; uint8_t v___y_367_; lean_object* v___x_368_; lean_object* v_traceState_369_; lean_object* v_env_370_; lean_object* v_nextMacroScope_371_; lean_object* v_ngen_372_; lean_object* v_auxDeclNGen_373_; lean_object* v_cache_374_; lean_object* v_recordedDeps_375_; lean_object* v_messages_376_; lean_object* v_infoState_377_; lean_object* v_snapshotTasks_378_; lean_object* v___x_380_; uint8_t v_isShared_381_; uint8_t v_isSharedCheck_406_; 
v_ref_365_ = lean_ctor_get(v___y_362_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8(v_msg_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
v___x_368_ = lean_st_ref_take(v___y_363_);
v_traceState_369_ = lean_ctor_get(v___x_368_, 4);
v_env_370_ = lean_ctor_get(v___x_368_, 0);
v_nextMacroScope_371_ = lean_ctor_get(v___x_368_, 1);
v_ngen_372_ = lean_ctor_get(v___x_368_, 2);
v_auxDeclNGen_373_ = lean_ctor_get(v___x_368_, 3);
v_cache_374_ = lean_ctor_get(v___x_368_, 5);
v_recordedDeps_375_ = lean_ctor_get(v___x_368_, 6);
v_messages_376_ = lean_ctor_get(v___x_368_, 7);
v_infoState_377_ = lean_ctor_get(v___x_368_, 8);
v_snapshotTasks_378_ = lean_ctor_get(v___x_368_, 9);
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_368_);
if (v_isSharedCheck_406_ == 0)
{
v___x_380_ = v___x_368_;
v_isShared_381_ = v_isSharedCheck_406_;
goto v_resetjp_379_;
}
else
{
lean_inc(v_snapshotTasks_378_);
lean_inc(v_infoState_377_);
lean_inc(v_messages_376_);
lean_inc(v_recordedDeps_375_);
lean_inc(v_cache_374_);
lean_inc(v_traceState_369_);
lean_inc(v_auxDeclNGen_373_);
lean_inc(v_ngen_372_);
lean_inc(v_nextMacroScope_371_);
lean_inc(v_env_370_);
lean_dec(v___x_368_);
v___x_380_ = lean_box(0);
v_isShared_381_ = v_isSharedCheck_406_;
goto v_resetjp_379_;
}
v_resetjp_379_:
{
uint64_t v_tid_382_; lean_object* v_traces_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_405_; 
v_tid_382_ = lean_ctor_get_uint64(v_traceState_369_, sizeof(void*)*1);
v_traces_383_ = lean_ctor_get(v_traceState_369_, 0);
v_isSharedCheck_405_ = !lean_is_exclusive(v_traceState_369_);
if (v_isSharedCheck_405_ == 0)
{
v___x_385_ = v_traceState_369_;
v_isShared_386_ = v_isSharedCheck_405_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_traces_383_);
lean_dec(v_traceState_369_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_405_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; double v___x_389_; uint8_t v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_387_ = lean_box(0);
v___x_388_ = lean_box(0);
v___x_389_ = lean_float_of_bits(0ULL);
v___x_390_ = 0;
v___x_391_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_392_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_392_, 0, v_cls_358_);
lean_ctor_set(v___x_392_, 1, v___x_388_);
lean_ctor_set(v___x_392_, 2, v___x_391_);
lean_ctor_set_float(v___x_392_, sizeof(void*)*3, v___x_389_);
lean_ctor_set_float(v___x_392_, sizeof(void*)*3 + 8, v___x_389_);
lean_ctor_set_uint8(v___x_392_, sizeof(void*)*3 + 16, v___x_390_);
v___x_393_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__1));
v___x_394_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_394_, 0, v___x_392_);
lean_ctor_set(v___x_394_, 1, v___y_366_);
lean_ctor_set(v___x_394_, 2, v___x_393_);
lean_inc(v_ref_365_);
v___x_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_395_, 0, v_ref_365_);
lean_ctor_set(v___x_395_, 1, v___x_394_);
v___x_396_ = l_Lean_PersistentArray_push___redArg(v_traces_383_, v___x_395_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_396_);
v___x_398_ = v___x_385_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v___x_396_);
lean_ctor_set_uint64(v_reuseFailAlloc_404_, sizeof(void*)*1, v_tid_382_);
v___x_398_ = v_reuseFailAlloc_404_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_400_; 
if (v_isShared_381_ == 0)
{
lean_ctor_set(v___x_380_, 4, v___x_398_);
v___x_400_ = v___x_380_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_403_; 
v_reuseFailAlloc_403_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_403_, 0, v_env_370_);
lean_ctor_set(v_reuseFailAlloc_403_, 1, v_nextMacroScope_371_);
lean_ctor_set(v_reuseFailAlloc_403_, 2, v_ngen_372_);
lean_ctor_set(v_reuseFailAlloc_403_, 3, v_auxDeclNGen_373_);
lean_ctor_set(v_reuseFailAlloc_403_, 4, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_403_, 5, v_cache_374_);
lean_ctor_set(v_reuseFailAlloc_403_, 6, v_recordedDeps_375_);
lean_ctor_set(v_reuseFailAlloc_403_, 7, v_messages_376_);
lean_ctor_set(v_reuseFailAlloc_403_, 8, v_infoState_377_);
lean_ctor_set(v_reuseFailAlloc_403_, 9, v_snapshotTasks_378_);
v___x_400_ = v_reuseFailAlloc_403_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
v___x_401_ = lean_st_ref_put(v___y_363_, v___x_400_);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_387_, v_tag_402_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_cls_407_, lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v_res_414_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg(v_cls_407_, v_msg_408_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
v_res_414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_414_, 0, _res.v0);
}
lean_dec(v___y_412_);
lean_dec_ref(v___y_411_);
lean_dec(v___y_410_);
lean_dec_ref(v___y_409_);
return v_res_414_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_415_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_416_; lean_object* v___x_417_; 
v___x_416_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_417_, 0, v___x_416_);
return v___x_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__1);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___dummy_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg();
return v_res_421_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(lean_object* v_keys_422_, lean_object* v_k_423_, uint8_t v_miss_424_, size_t v_i_425_){
_start:
{
size_t v___x_426_; uint8_t v___x_427_; 
v___x_426_ = lean_array_size(v_keys_422_);
v___x_427_ = lean_usize_dec_lt(v_i_425_, v___x_426_);
if (v___x_427_ == 0)
{
return v_miss_424_;
}
else
{
lean_object* v_key_428_; uint8_t v___x_429_; 
v_key_428_ = lean_array_uget_borrowed(v_keys_422_, v_i_425_);
v___x_429_ = l_Lean_instBEqExtraModUse_beq(v_k_423_, v_key_428_);
if (v___x_429_ == 0)
{
size_t v___x_430_; size_t v___x_431_; 
v___x_430_ = ((size_t)1ULL);
v___x_431_ = lean_usize_add(v_i_425_, v___x_430_);
v_i_425_ = v___x_431_;
goto _start;
}
else
{
return v___x_429_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg___boxed(lean_object* v_keys_433_, lean_object* v_k_434_, lean_object* v_miss_435_, lean_object* v_i_436_){
_start:
{
uint8_t v_miss_boxed_437_; size_t v_i_boxed_438_; uint8_t v_res_439_; lean_object* v_r_440_; 
v_miss_boxed_437_ = lean_unbox(v_miss_435_);
v_i_boxed_438_ = lean_unbox_usize(v_i_436_);
lean_dec(v_i_436_);
v_res_439_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_keys_433_, v_k_434_, v_miss_boxed_437_, v_i_boxed_438_);
lean_dec_ref(v_k_434_);
lean_dec_ref(v_keys_433_);
v_r_440_ = lean_box(v_res_439_);
return v_r_440_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_441_, size_t v_x_442_, lean_object* v_x_443_){
_start:
{
if (lean_ptr_tag(v_x_441_) == 0)
{
lean_object* v_es_444_; lean_object* v___x_445_; size_t v___x_446_; size_t v___x_447_; lean_object* v_j_448_; lean_object* v___x_449_; 
v_es_444_ = lean_ctor_get(v_x_441_, 0);
v___x_445_ = lean_box(2);
v___x_446_ = ((size_t)31ULL);
v___x_447_ = lean_usize_land(v_x_442_, v___x_446_);
v_j_448_ = lean_usize_to_nat(v___x_447_);
v___x_449_ = lean_array_get_borrowed(v___x_445_, v_es_444_, v_j_448_);
lean_dec(v_j_448_);
switch(lean_obj_tag(v___x_449_))
{
case 0:
{
lean_object* v_key_450_; uint8_t v___x_451_; 
v_key_450_ = lean_ctor_get(v___x_449_, 0);
v___x_451_ = l_Lean_instBEqExtraModUse_beq(v_x_443_, v_key_450_);
return v___x_451_;
}
case 1:
{
lean_object* v_node_452_; size_t v___x_453_; size_t v___x_454_; 
v_node_452_ = lean_ctor_get(v___x_449_, 0);
v___x_453_ = ((size_t)5ULL);
v___x_454_ = lean_usize_shift_right(v_x_442_, v___x_453_);
v_x_441_ = v_node_452_;
v_x_442_ = v___x_454_;
goto _start;
}
case 2:
{
uint8_t v___x_456_; 
v___x_456_ = 0;
return v___x_456_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_457_; uint8_t v___x_458_; size_t v_i_459_; uint8_t v___x_460_; 
v_ks_457_ = lean_ctor_get(v_x_441_, 0);
v___x_458_ = 0;
v_i_459_ = ((size_t)0ULL);
v___x_460_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_ks_457_, v_x_443_, v___x_458_, v_i_459_);
return v___x_460_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_x_461_, lean_object* v_x_462_, lean_object* v_x_463_){
_start:
{
size_t v_x_9986__boxed_464_; uint8_t v_res_465_; lean_object* v_r_466_; 
v_x_9986__boxed_464_ = lean_unbox_usize(v_x_462_);
lean_dec(v_x_462_);
v_res_465_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg(v_x_461_, v_x_9986__boxed_464_, v_x_463_);
lean_dec_ref(v_x_463_);
lean_dec_ref(v_x_461_);
v_r_466_ = lean_box(v_res_465_);
return v_r_466_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg(lean_object* v_x_467_, lean_object* v_x_468_){
_start:
{
uint64_t v___x_469_; size_t v___x_470_; uint8_t v___x_471_; 
v___x_469_ = l_Lean_instHashableExtraModUse_hash(v_x_468_);
v___x_470_ = lean_uint64_to_usize(v___x_469_);
v___x_471_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg(v_x_467_, v___x_470_, v_x_468_);
return v___x_471_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_472_, lean_object* v_x_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg(v_x_472_, v_x_473_);
lean_dec_ref(v_x_473_);
lean_dec_ref(v_x_472_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
return v___x_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg(){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___closed__0);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v___dummy_480_){
_start:
{
lean_object* v_res_481_; 
v_res_481_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg();
return v_res_481_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___lam__0(lean_object* v_addEntryFn_482_, lean_object* v_entry_483_, lean_object* v_s_484_){
_start:
{
lean_object* v_importedEntries_485_; lean_object* v_state_486_; lean_object* v___x_488_; uint8_t v_isShared_489_; uint8_t v_isSharedCheck_494_; 
v_importedEntries_485_ = lean_ctor_get(v_s_484_, 0);
v_state_486_ = lean_ctor_get(v_s_484_, 1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_s_484_);
if (v_isSharedCheck_494_ == 0)
{
v___x_488_ = v_s_484_;
v_isShared_489_ = v_isSharedCheck_494_;
goto v_resetjp_487_;
}
else
{
lean_inc(v_state_486_);
lean_inc(v_importedEntries_485_);
lean_dec(v_s_484_);
v___x_488_ = lean_box(0);
v_isShared_489_ = v_isSharedCheck_494_;
goto v_resetjp_487_;
}
v_resetjp_487_:
{
lean_object* v_state_490_; lean_object* v___x_492_; 
v_state_490_ = lean_apply_2(v_addEntryFn_482_, v_state_486_, v_entry_483_);
if (v_isShared_489_ == 0)
{
lean_ctor_set(v___x_488_, 1, v_state_490_);
v___x_492_ = v___x_488_;
goto v_reusejp_491_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_importedEntries_485_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_state_490_);
v___x_492_ = v_reuseFailAlloc_493_;
goto v_reusejp_491_;
}
v_reusejp_491_:
{
return v___x_492_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg___closed__0);
v___x_496_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
return v___x_496_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_497_; lean_object* v___x_498_; 
v___x_497_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0);
v___x_498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_498_, 0, v___x_497_);
lean_ctor_set(v___x_498_, 1, v___x_497_);
return v___x_498_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5___redArg();
return v___x_499_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_500_; lean_object* v___x_501_; 
v___x_500_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0);
v___x_501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_501_, 0, v___x_500_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
return v___x_501_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_502_ = lean_unsigned_to_nat(0u);
v___x_503_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0);
v___x_504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_504_, 0, v___x_503_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
lean_ctor_set(v___x_504_, 2, v___x_502_);
return v___x_504_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3___redArg();
return v___x_505_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6(void){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5);
v___x_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_507_, 0, v___x_506_);
lean_ctor_set(v___x_507_, 1, v___x_506_);
return v___x_507_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v___x_508_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5);
v___x_509_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__6);
v___x_510_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__4);
v___x_511_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__3);
v___x_512_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__0);
v___x_513_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2);
v___x_514_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
lean_ctor_set(v___x_514_, 1, v___x_512_);
lean_ctor_set(v___x_514_, 2, v___x_511_);
lean_ctor_set(v___x_514_, 3, v___x_512_);
lean_ctor_set(v___x_514_, 4, v___x_512_);
lean_ctor_set(v___x_514_, 5, v___x_512_);
lean_ctor_set(v___x_514_, 6, v___x_510_);
lean_ctor_set(v___x_514_, 7, v___x_509_);
lean_ctor_set(v___x_514_, 8, v___x_508_);
return v___x_514_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8(void){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_515_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9(void){
_start:
{
lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_516_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__8);
v___x_517_ = lean_thunk_pure(v___x_516_);
return v___x_517_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10(void){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_518_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__9);
v___x_519_ = lean_box(0);
v___x_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_519_);
lean_ctor_set(v___x_520_, 1, v___x_518_);
return v___x_520_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11(void){
_start:
{
lean_object* v___x_521_; lean_object* v___x_522_; 
v___x_521_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__10);
v___x_522_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_521_);
return v___x_522_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__14));
v___x_528_ = l_Lean_stringToMessageData(v___x_527_);
return v___x_528_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17(void){
_start:
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__16));
v___x_531_ = l_Lean_stringToMessageData(v___x_530_);
return v___x_531_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18(void){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg___closed__0));
v___x_533_ = l_Lean_stringToMessageData(v___x_532_);
return v___x_533_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21(void){
_start:
{
lean_object* v_cls_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v_cls_537_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__13));
v___x_538_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__20));
v___x_539_ = l_Lean_Name_append(v___x_538_, v_cls_537_);
return v___x_539_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23(void){
_start:
{
lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_541_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__22));
v___x_542_ = l_Lean_stringToMessageData(v___x_541_);
return v___x_542_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; 
v___x_544_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__24));
v___x_545_ = l_Lean_stringToMessageData(v___x_544_);
return v___x_545_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0(lean_object* v_mod_550_, uint8_t v_isMeta_551_, lean_object* v_hint_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; lean_object* v___x_592_; lean_object* v_env_593_; uint8_t v_isExporting_594_; lean_object* v_entry_595_; lean_object* v___x_596_; lean_object* v_env_597_; lean_object* v___x_598_; lean_object* v_toEnvExtension_599_; lean_object* v_addEntryFn_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v_state_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_692_; 
v___x_592_ = lean_st_ref_get(v___y_558_);
v_env_593_ = lean_ctor_get(v___x_592_, 0);
lean_inc_ref(v_env_593_);
lean_dec(v___x_592_);
v_isExporting_594_ = lean_ctor_get_uint8(v_env_593_, sizeof(void*)*13);
lean_dec_ref(v_env_593_);
lean_inc(v_mod_550_);
v_entry_595_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_595_, 0, v_mod_550_);
lean_ctor_set_uint8(v_entry_595_, sizeof(void*)*1, v_isExporting_594_);
lean_ctor_set_uint8(v_entry_595_, sizeof(void*)*1 + 1, v_isMeta_551_);
v___x_596_ = lean_st_ref_get(v___y_558_);
v_env_597_ = lean_ctor_get(v___x_596_, 0);
lean_inc_ref(v_env_597_);
lean_dec(v___x_596_);
v___x_598_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_599_ = lean_ctor_get(v___x_598_, 0);
v_addEntryFn_600_ = lean_ctor_get(v___x_598_, 3);
v___x_601_ = lean_box(1);
v___x_602_ = lean_box(0);
v___x_603_ = 0;
v___x_604_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__11);
v___x_605_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_604_, v_toEnvExtension_599_, v_env_597_, v___x_601_, v___x_602_, v___x_603_);
lean_dec_ref(v_env_597_);
v_state_606_ = lean_ctor_get(v___x_605_, 1);
v_isSharedCheck_692_ = !lean_is_exclusive(v___x_605_);
if (v_isSharedCheck_692_ == 0)
{
lean_object* v_unused_693_; 
v_unused_693_ = lean_ctor_get(v___x_605_, 0);
lean_dec(v_unused_693_);
v___x_608_ = v___x_605_;
v_isShared_609_ = v_isSharedCheck_692_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_state_606_);
lean_dec(v___x_605_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_692_;
goto v_resetjp_607_;
}
v___jp_560_:
{
lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v_mctx_576_; lean_object* v_zetaDeltaFVarIds_577_; lean_object* v_postponed_578_; lean_object* v_diag_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_590_; 
v___x_572_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1);
v___x_573_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_573_, 0, v___y_571_);
lean_ctor_set(v___x_573_, 1, v___y_566_);
lean_ctor_set(v___x_573_, 2, v___y_565_);
lean_ctor_set(v___x_573_, 3, v___y_568_);
lean_ctor_set(v___x_573_, 4, v___y_567_);
lean_ctor_set(v___x_573_, 5, v___x_572_);
lean_ctor_set(v___x_573_, 6, v___y_562_);
lean_ctor_set(v___x_573_, 7, v___y_564_);
lean_ctor_set(v___x_573_, 8, v___y_569_);
lean_ctor_set(v___x_573_, 9, v___y_563_);
v___x_574_ = lean_st_ref_put(v___y_561_, v___x_573_);
v___x_575_ = lean_st_ref_take(v___y_570_);
v_mctx_576_ = lean_ctor_get(v___x_575_, 0);
v_zetaDeltaFVarIds_577_ = lean_ctor_get(v___x_575_, 2);
v_postponed_578_ = lean_ctor_get(v___x_575_, 3);
v_diag_579_ = lean_ctor_get(v___x_575_, 4);
v_isSharedCheck_590_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_590_ == 0)
{
lean_object* v_unused_591_; 
v_unused_591_ = lean_ctor_get(v___x_575_, 1);
lean_dec(v_unused_591_);
v___x_581_ = v___x_575_;
v_isShared_582_ = v_isSharedCheck_590_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_diag_579_);
lean_inc(v_postponed_578_);
lean_inc(v_zetaDeltaFVarIds_577_);
lean_inc(v_mctx_576_);
lean_dec(v___x_575_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_590_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_586_; 
v___x_583_ = lean_box(0);
v___x_584_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7);
if (v_isShared_582_ == 0)
{
lean_ctor_set(v___x_581_, 1, v___x_584_);
v___x_586_ = v___x_581_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_mctx_576_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v___x_584_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_zetaDeltaFVarIds_577_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v_postponed_578_);
lean_ctor_set(v_reuseFailAlloc_589_, 4, v_diag_579_);
v___x_586_ = v_reuseFailAlloc_589_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_587_; uint8_t v_tag_588_; 
v___x_587_ = lean_st_ref_put(v___y_570_, v___x_586_);
v_tag_588_ = 0;
struct lean_results_1 _res = {v___x_583_, v_tag_588_};
return _res;
}
}
}
v_resetjp_607_:
{
lean_object* v_snd_610_; lean_object* v___x_612_; uint8_t v_isShared_613_; uint8_t v_isSharedCheck_690_; 
v_snd_610_ = lean_ctor_get(v_state_606_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_state_606_);
if (v_isSharedCheck_690_ == 0)
{
lean_object* v_unused_691_; 
v_unused_691_ = lean_ctor_get(v_state_606_, 0);
lean_dec(v_unused_691_);
v___x_612_ = v_state_606_;
v_isShared_613_ = v_isSharedCheck_690_;
goto v_resetjp_611_;
}
else
{
lean_inc(v_snd_610_);
lean_dec(v_state_606_);
v___x_612_ = lean_box(0);
v_isShared_613_ = v_isSharedCheck_690_;
goto v_resetjp_611_;
}
v_resetjp_611_:
{
lean_object* v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_thunk_get_own(v_snd_610_);
lean_dec(v_snd_610_);
v___x_615_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg(v___x_614_, v_entry_595_);
lean_dec(v___x_614_);
if (v___x_615_ == 0)
{
lean_object* v_toCold_616_; lean_object* v_options_617_; lean_object* v_inheritedTraceOptions_618_; uint8_t v_hasTrace_619_; lean_object* v___f_620_; uint8_t v___x_621_; lean_object* v___y_623_; lean_object* v___y_624_; 
v_toCold_616_ = lean_ctor_get(v___y_557_, 0);
v_options_617_ = lean_ctor_get(v_toCold_616_, 2);
v_inheritedTraceOptions_618_ = lean_ctor_get(v_toCold_616_, 11);
v_hasTrace_619_ = lean_ctor_get_uint8(v_options_617_, sizeof(void*)*1);
lean_inc(v_addEntryFn_600_);
v___f_620_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___lam__0), 3, 2);
lean_closure_set(v___f_620_, 0, v_addEntryFn_600_);
lean_closure_set(v___f_620_, 1, v_entry_595_);
v___x_621_ = 1;
if (v_hasTrace_619_ == 0)
{
lean_del_object(v___x_612_);
lean_del_object(v___x_608_);
lean_dec(v_hint_552_);
lean_dec(v_mod_550_);
v___y_623_ = v___y_556_;
v___y_624_ = v___y_558_;
goto v___jp_622_;
}
else
{
lean_object* v_cls_650_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___y_660_; lean_object* v___y_661_; lean_object* v___x_675_; uint8_t v___x_676_; 
v_cls_650_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__13));
v___x_675_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__21);
v___x_676_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_618_, v_options_617_, v___x_675_);
if (v___x_676_ == 0)
{
lean_del_object(v___x_612_);
lean_del_object(v___x_608_);
lean_dec(v_hint_552_);
lean_dec(v_mod_550_);
v___y_623_ = v___y_556_;
v___y_624_ = v___y_558_;
goto v___jp_622_;
}
else
{
lean_object* v___x_677_; lean_object* v___y_679_; 
v___x_677_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__23);
if (v_isExporting_594_ == 0)
{
lean_object* v___x_686_; 
v___x_686_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__28));
v___y_679_ = v___x_686_;
goto v___jp_678_;
}
else
{
lean_object* v___x_687_; 
v___x_687_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__29));
v___y_679_ = v___x_687_;
goto v___jp_678_;
}
v___jp_678_:
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; 
lean_inc_ref(v___y_679_);
v___x_680_ = l_Lean_stringToMessageData(v___y_679_);
v___x_681_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_677_);
lean_ctor_set(v___x_681_, 1, v___x_680_);
v___x_682_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__25);
v___x_683_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_683_, 0, v___x_681_);
lean_ctor_set(v___x_683_, 1, v___x_682_);
if (v_isMeta_551_ == 0)
{
lean_object* v___x_684_; 
v___x_684_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__26));
v___y_660_ = v___x_683_;
v___y_661_ = v___x_684_;
goto v___jp_659_;
}
else
{
lean_object* v___x_685_; 
v___x_685_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__27));
v___y_660_ = v___x_683_;
v___y_661_ = v___x_685_;
goto v___jp_659_;
}
}
}
v___jp_651_:
{
lean_object* v___x_655_; 
if (v_isShared_613_ == 0)
{
lean_ctor_set_tag(v___x_612_, 8);
lean_ctor_set(v___x_612_, 1, v___y_653_);
lean_ctor_set(v___x_612_, 0, v___y_652_);
v___x_655_ = v___x_612_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___y_652_);
lean_ctor_set(v_reuseFailAlloc_658_, 1, v___y_653_);
v___x_655_ = v_reuseFailAlloc_658_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
lean_object* v___y_656_; uint8_t v___y_657_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg(v_cls_650_, v___x_655_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_656_ = _res.v0;
v___y_657_ = _res.v1;
}
if (v___y_657_ == 0)
{
lean_dec(v___y_656_);
v___y_623_ = v___y_556_;
v___y_624_ = v___y_558_;
goto v___jp_622_;
}
else
{
lean_dec_ref(v___f_620_);
struct lean_results_1 _res = {v___y_656_, v___y_657_};
return _res;
}
}
}
v___jp_659_:
{
lean_object* v___x_662_; lean_object* v___x_664_; 
lean_inc_ref(v___y_661_);
v___x_662_ = l_Lean_stringToMessageData(v___y_661_);
if (v_isShared_609_ == 0)
{
lean_ctor_set_tag(v___x_608_, 8);
lean_ctor_set(v___x_608_, 1, v___x_662_);
lean_ctor_set(v___x_608_, 0, v___y_660_);
v___x_664_ = v___x_608_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___y_660_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v___x_662_);
v___x_664_ = v_reuseFailAlloc_674_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_665_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__15);
v___x_666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_664_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = l_Lean_MessageData_ofName(v_mod_550_);
v___x_668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_668_, 0, v___x_666_);
lean_ctor_set(v___x_668_, 1, v___x_667_);
v___x_669_ = l_Lean_Name_isAnonymous(v_hint_552_);
if (v___x_669_ == 0)
{
lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
v___x_670_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__17);
v___x_671_ = l_Lean_MessageData_ofName(v_hint_552_);
v___x_672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_672_, 0, v___x_670_);
lean_ctor_set(v___x_672_, 1, v___x_671_);
v___y_652_ = v___x_668_;
v___y_653_ = v___x_672_;
goto v___jp_651_;
}
else
{
lean_object* v___x_673_; 
lean_dec(v_hint_552_);
v___x_673_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__18);
v___y_652_ = v___x_668_;
v___y_653_ = v___x_673_;
goto v___jp_651_;
}
}
}
}
v___jp_622_:
{
lean_object* v___x_625_; uint8_t v_logWrites_626_; 
v___x_625_ = lean_st_ref_take(v___y_624_);
v_logWrites_626_ = lean_ctor_get_uint8(v_toEnvExtension_599_, sizeof(void*)*6);
if (v_logWrites_626_ == 0)
{
lean_object* v_env_627_; lean_object* v_nextMacroScope_628_; lean_object* v_ngen_629_; lean_object* v_auxDeclNGen_630_; lean_object* v_traceState_631_; lean_object* v_recordedDeps_632_; lean_object* v_messages_633_; lean_object* v_infoState_634_; lean_object* v_snapshotTasks_635_; lean_object* v_asyncMode_636_; lean_object* v___x_637_; 
v_env_627_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_env_627_);
v_nextMacroScope_628_ = lean_ctor_get(v___x_625_, 1);
lean_inc(v_nextMacroScope_628_);
v_ngen_629_ = lean_ctor_get(v___x_625_, 2);
lean_inc_ref(v_ngen_629_);
v_auxDeclNGen_630_ = lean_ctor_get(v___x_625_, 3);
lean_inc_ref(v_auxDeclNGen_630_);
v_traceState_631_ = lean_ctor_get(v___x_625_, 4);
lean_inc_ref(v_traceState_631_);
v_recordedDeps_632_ = lean_ctor_get(v___x_625_, 6);
lean_inc_ref(v_recordedDeps_632_);
v_messages_633_ = lean_ctor_get(v___x_625_, 7);
lean_inc_ref(v_messages_633_);
v_infoState_634_ = lean_ctor_get(v___x_625_, 8);
lean_inc_ref(v_infoState_634_);
v_snapshotTasks_635_ = lean_ctor_get(v___x_625_, 9);
lean_inc_ref(v_snapshotTasks_635_);
lean_dec(v___x_625_);
v_asyncMode_636_ = lean_ctor_get(v_toEnvExtension_599_, 2);
lean_inc_ref(v_toEnvExtension_599_);
v___x_637_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_599_, v_env_627_, v___f_620_, v_asyncMode_636_, v___x_602_, v___x_621_);
v___y_561_ = v___y_624_;
v___y_562_ = v_recordedDeps_632_;
v___y_563_ = v_snapshotTasks_635_;
v___y_564_ = v_messages_633_;
v___y_565_ = v_ngen_629_;
v___y_566_ = v_nextMacroScope_628_;
v___y_567_ = v_traceState_631_;
v___y_568_ = v_auxDeclNGen_630_;
v___y_569_ = v_infoState_634_;
v___y_570_ = v___y_623_;
v___y_571_ = v___x_637_;
goto v___jp_560_;
}
else
{
lean_object* v_env_638_; lean_object* v_nextMacroScope_639_; lean_object* v_ngen_640_; lean_object* v_auxDeclNGen_641_; lean_object* v_traceState_642_; lean_object* v_recordedDeps_643_; lean_object* v_messages_644_; lean_object* v_infoState_645_; lean_object* v_snapshotTasks_646_; lean_object* v_asyncMode_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v_env_638_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_env_638_);
v_nextMacroScope_639_ = lean_ctor_get(v___x_625_, 1);
lean_inc(v_nextMacroScope_639_);
v_ngen_640_ = lean_ctor_get(v___x_625_, 2);
lean_inc_ref(v_ngen_640_);
v_auxDeclNGen_641_ = lean_ctor_get(v___x_625_, 3);
lean_inc_ref(v_auxDeclNGen_641_);
v_traceState_642_ = lean_ctor_get(v___x_625_, 4);
lean_inc_ref(v_traceState_642_);
v_recordedDeps_643_ = lean_ctor_get(v___x_625_, 6);
lean_inc_ref(v_recordedDeps_643_);
v_messages_644_ = lean_ctor_get(v___x_625_, 7);
lean_inc_ref(v_messages_644_);
v_infoState_645_ = lean_ctor_get(v___x_625_, 8);
lean_inc_ref(v_infoState_645_);
v_snapshotTasks_646_ = lean_ctor_get(v___x_625_, 9);
lean_inc_ref(v_snapshotTasks_646_);
lean_dec(v___x_625_);
v_asyncMode_647_ = lean_ctor_get(v_toEnvExtension_599_, 2);
lean_inc_ref_n(v_toEnvExtension_599_, 2);
v___x_648_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_599_, v_env_638_);
lean_dec_ref(v_env_638_);
v___x_649_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_599_, v___x_648_, v___f_620_, v_asyncMode_647_, v___x_602_, v___x_621_);
v___y_561_ = v___y_624_;
v___y_562_ = v_recordedDeps_643_;
v___y_563_ = v_snapshotTasks_646_;
v___y_564_ = v_messages_644_;
v___y_565_ = v_ngen_640_;
v___y_566_ = v_nextMacroScope_639_;
v___y_567_ = v_traceState_642_;
v___y_568_ = v_auxDeclNGen_641_;
v___y_569_ = v_infoState_645_;
v___y_570_ = v___y_623_;
v___y_571_ = v___x_649_;
goto v___jp_560_;
}
}
}
else
{
lean_object* v___x_688_; uint8_t v_tag_689_; 
lean_del_object(v___x_612_);
lean_del_object(v___x_608_);
lean_dec_ref_known(v_entry_595_, 1);
lean_dec(v_hint_552_);
lean_dec(v_mod_550_);
v___x_688_ = lean_box(0);
v_tag_689_ = 0;
struct lean_results_1 _res = {v___x_688_, v_tag_689_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___boxed(lean_object* v_mod_694_, lean_object* v_isMeta_695_, lean_object* v_hint_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
uint8_t v_isMeta_boxed_704_; lean_object* v_res_705_; 
v_isMeta_boxed_704_ = lean_unbox(v_isMeta_695_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0(v_mod_694_, v_isMeta_boxed_704_, v_hint_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_);
v_res_705_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_705_, 0, _res.v0);
}
lean_dec(v___y_702_);
lean_dec_ref(v___y_701_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
return v_res_705_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1(lean_object* v___x_706_, lean_object* v_declName_707_, lean_object* v_as_708_, size_t v_sz_709_, size_t v_i_710_, lean_object* v_b_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
uint8_t v___x_719_; 
v___x_719_ = lean_usize_dec_lt(v_i_710_, v_sz_709_);
if (v___x_719_ == 0)
{
uint8_t v_tag_720_; 
lean_dec(v_declName_707_);
v_tag_720_ = 0;
struct lean_results_1 _res = {v_b_711_, v_tag_720_};
return _res;
}
else
{
lean_object* v___x_721_; lean_object* v_modules_722_; lean_object* v___x_723_; lean_object* v_a_724_; lean_object* v___x_725_; lean_object* v_toImport_726_; lean_object* v_module_727_; lean_object* v___x_728_; uint8_t v___x_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v___x_721_ = l_Lean_Environment_header(v___x_706_);
v_modules_722_ = lean_ctor_get(v___x_721_, 3);
lean_inc_ref(v_modules_722_);
lean_dec_ref(v___x_721_);
v___x_723_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_724_ = lean_array_uget_borrowed(v_as_708_, v_i_710_);
v___x_725_ = lean_array_get(v___x_723_, v_modules_722_, v_a_724_);
lean_dec_ref(v_modules_722_);
v_toImport_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc_ref(v_toImport_726_);
lean_dec(v___x_725_);
v_module_727_ = lean_ctor_get(v_toImport_726_, 0);
lean_inc(v_module_727_);
lean_dec_ref(v_toImport_726_);
v___x_728_ = lean_box(0);
v___x_729_ = 0;
lean_inc(v_declName_707_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0(v_module_727_, v___x_729_, v_declName_707_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
size_t v___x_732_; size_t v___x_733_; 
lean_dec(v___y_730_);
v___x_732_ = ((size_t)1ULL);
v___x_733_ = lean_usize_add(v_i_710_, v___x_732_);
v_i_710_ = v___x_733_;
v_b_711_ = v___x_728_;
goto _start;
}
else
{
lean_dec(v_declName_707_);
struct lean_results_1 _res = {v___y_730_, v___y_731_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1___boxed(lean_object* v___x_736_, lean_object* v_declName_737_, lean_object* v_as_738_, lean_object* v_sz_739_, lean_object* v_i_740_, lean_object* v_b_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
size_t v_sz_boxed_749_; size_t v_i_boxed_750_; lean_object* v_res_751_; 
v_sz_boxed_749_ = lean_unbox_usize(v_sz_739_);
lean_dec(v_sz_739_);
v_i_boxed_750_ = lean_unbox_usize(v_i_740_);
lean_dec(v_i_740_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1(v___x_736_, v_declName_737_, v_as_738_, v_sz_boxed_749_, v_i_boxed_750_, v_b_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v_res_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_751_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec(v___y_743_);
lean_dec_ref(v___y_742_);
lean_dec_ref(v_as_738_);
lean_dec_ref(v___x_736_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg(lean_object* v_a_752_, lean_object* v_x_753_){
_start:
{
if (!lean_is_scalar(v_x_753_))
{
lean_object* v_key_755_; lean_object* v_value_756_; lean_object* v_tail_757_; uint8_t v___x_758_; 
v_key_755_ = lean_ctor_get(v_x_753_, 0);
v_value_756_ = lean_ctor_get(v_x_753_, 1);
v_tail_757_ = lean_ctor_get(v_x_753_, 2);
v___x_758_ = lean_name_eq(v_key_755_, v_a_752_);
if (v___x_758_ == 0)
{
v_x_753_ = v_tail_757_;
goto _start;
}
else
{
lean_object* v___x_760_; 
lean_inc(v_value_756_);
v___x_760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_760_, 0, v_value_756_);
return v___x_760_;
}
}
else
{
lean_object* v___x_754_; 
v___x_754_ = lean_box(0);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg___boxed(lean_object* v_a_761_, lean_object* v_x_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg(v_a_761_, v_x_762_);
lean_dec(v_x_762_);
lean_dec(v_a_761_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg(lean_object* v_m_764_, lean_object* v_a_765_){
_start:
{
lean_object* v_buckets_766_; lean_object* v___x_767_; uint64_t v___y_769_; 
v_buckets_766_ = lean_ctor_get(v_m_764_, 1);
v___x_767_ = lean_array_get_size(v_buckets_766_);
if (lean_obj_tag(v_a_765_) == 0)
{
uint64_t v___x_783_; 
v___x_783_ = 1723ULL;
v___y_769_ = v___x_783_;
goto v___jp_768_;
}
else
{
uint64_t v_hash_784_; 
v_hash_784_ = lean_ctor_get_uint64(v_a_765_, sizeof(void*)*2);
v___y_769_ = v_hash_784_;
goto v___jp_768_;
}
v___jp_768_:
{
uint64_t v___x_770_; uint64_t v___x_771_; uint64_t v_fold_772_; uint64_t v___x_773_; uint64_t v___x_774_; uint64_t v___x_775_; size_t v___x_776_; size_t v___x_777_; size_t v___x_778_; size_t v___x_779_; size_t v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_770_ = 32ULL;
v___x_771_ = lean_uint64_shift_right(v___y_769_, v___x_770_);
v_fold_772_ = lean_uint64_xor(v___y_769_, v___x_771_);
v___x_773_ = 16ULL;
v___x_774_ = lean_uint64_shift_right(v_fold_772_, v___x_773_);
v___x_775_ = lean_uint64_xor(v_fold_772_, v___x_774_);
v___x_776_ = lean_uint64_to_usize(v___x_775_);
v___x_777_ = lean_usize_of_nat(v___x_767_);
v___x_778_ = ((size_t)1ULL);
v___x_779_ = lean_usize_sub(v___x_777_, v___x_778_);
v___x_780_ = lean_usize_land(v___x_776_, v___x_779_);
v___x_781_ = lean_array_uget_borrowed(v_buckets_766_, v___x_780_);
v___x_782_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg(v_a_765_, v___x_781_);
return v___x_782_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg___boxed(lean_object* v_m_785_, lean_object* v_a_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg(v_m_785_, v_a_786_);
lean_dec(v_a_786_);
lean_dec_ref(v_m_785_);
return v_res_787_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0(void){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_Std_HashMap_instInhabited___redArg();
return v___x_788_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1(void){
_start:
{
lean_object* v___x_789_; lean_object* v___x_790_; 
v___x_789_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__0);
v___x_790_ = lean_thunk_pure(v___x_789_);
return v___x_790_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2(void){
_start:
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v___x_791_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__1);
v___x_792_ = lean_box(0);
v___x_793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_793_, 0, v___x_792_);
lean_ctor_set(v___x_793_, 1, v___x_791_);
return v___x_793_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3(void){
_start:
{
lean_object* v___x_794_; lean_object* v___x_795_; 
v___x_794_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__2);
v___x_795_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_794_);
return v___x_795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0(lean_object* v_declName_798_, uint8_t v_isMeta_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
lean_object* v___x_807_; lean_object* v_env_811_; lean_object* v___y_813_; lean_object* v___x_820_; 
v___x_807_ = lean_st_ref_get(v___y_805_);
v_env_811_ = lean_ctor_get(v___x_807_, 0);
lean_inc_ref(v_env_811_);
lean_dec(v___x_807_);
v___x_820_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_811_, v_declName_798_);
if (!lean_is_scalar(v___x_820_))
{
lean_object* v_val_821_; lean_object* v___x_822_; lean_object* v_modules_823_; lean_object* v___x_824_; uint8_t v___x_825_; 
v_val_821_ = lean_ctor_get(v___x_820_, 0);
lean_inc(v_val_821_);
lean_dec_ref_known(v___x_820_, 1);
v___x_822_ = l_Lean_Environment_header(v_env_811_);
v_modules_823_ = lean_ctor_get(v___x_822_, 3);
lean_inc_ref(v_modules_823_);
lean_dec_ref(v___x_822_);
v___x_824_ = lean_array_get_size(v_modules_823_);
v___x_825_ = lean_nat_dec_lt(v_val_821_, v___x_824_);
if (v___x_825_ == 0)
{
lean_dec_ref(v_modules_823_);
lean_dec(v_val_821_);
lean_dec_ref(v_env_811_);
lean_dec(v_declName_798_);
goto v___jp_808_;
}
else
{
lean_object* v___x_826_; lean_object* v___x_827_; uint8_t v___y_829_; 
v___x_826_ = lean_array_fget(v_modules_823_, v_val_821_);
lean_dec(v_val_821_);
lean_dec_ref(v_modules_823_);
v___x_827_ = lean_st_ref_get(v___y_805_);
if (v_isMeta_799_ == 0)
{
lean_dec(v___x_827_);
v___y_829_ = v_isMeta_799_;
goto v___jp_828_;
}
else
{
lean_object* v_env_847_; lean_object* v___x_848_; uint8_t v___x_849_; 
v_env_847_ = lean_ctor_get(v___x_827_, 0);
lean_inc_ref(v_env_847_);
lean_dec(v___x_827_);
v___x_848_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_847_, v_declName_798_);
lean_inc(v_declName_798_);
v___x_849_ = l_Lean_isMarkedMeta(v_env_847_, v_declName_798_, v___x_848_);
lean_dec(v___x_848_);
lean_dec_ref(v_env_847_);
if (v___x_849_ == 0)
{
v___y_829_ = v_isMeta_799_;
goto v___jp_828_;
}
else
{
uint8_t v___x_850_; 
v___x_850_ = 0;
v___y_829_ = v___x_850_;
goto v___jp_828_;
}
}
v___jp_828_:
{
lean_object* v_toImport_830_; lean_object* v_module_831_; lean_object* v___y_832_; uint8_t v___y_833_; 
v_toImport_830_ = lean_ctor_get(v___x_826_, 0);
lean_inc_ref(v_toImport_830_);
lean_dec(v___x_826_);
v_module_831_ = lean_ctor_get(v_toImport_830_, 0);
lean_inc(v_module_831_);
lean_dec_ref(v_toImport_830_);
lean_inc(v_declName_798_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0(v_module_831_, v___y_829_, v_declName_798_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_832_ = _res.v0;
v___y_833_ = _res.v1;
}
if (v___y_833_ == 0)
{
lean_object* v___x_834_; lean_object* v_toEnvExtension_835_; lean_object* v___x_836_; lean_object* v___x_837_; uint8_t v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v_state_841_; lean_object* v_snd_842_; lean_object* v___x_843_; lean_object* v___x_844_; 
lean_dec(v___y_832_);
v___x_834_ = l_Lean_indirectModUseExt;
v_toEnvExtension_835_ = lean_ctor_get(v___x_834_, 0);
v___x_836_ = lean_box(1);
v___x_837_ = lean_box(0);
v___x_838_ = 0;
v___x_839_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__3);
v___x_840_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_839_, v_toEnvExtension_835_, v_env_811_, v___x_836_, v___x_837_, v___x_838_);
v_state_841_ = lean_ctor_get(v___x_840_, 1);
lean_inc(v_state_841_);
lean_dec(v___x_840_);
v_snd_842_ = lean_ctor_get(v_state_841_, 1);
lean_inc(v_snd_842_);
lean_dec(v_state_841_);
v___x_843_ = lean_thunk_get_own(v_snd_842_);
lean_dec(v_snd_842_);
v___x_844_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg(v___x_843_, v_declName_798_);
lean_dec(v___x_843_);
if (!lean_is_scalar(v___x_844_))
{
lean_object* v_val_846_; 
v_val_846_ = lean_ctor_get(v___x_844_, 0);
lean_inc(v_val_846_);
lean_dec_ref_known(v___x_844_, 1);
v___y_813_ = v_val_846_;
goto v___jp_812_;
}
else
{
lean_object* v___x_845_; 
v___x_845_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___closed__4));
v___y_813_ = v___x_845_;
goto v___jp_812_;
}
}
else
{
lean_dec_ref(v_env_811_);
lean_dec(v_declName_798_);
struct lean_results_1 _res = {v___y_832_, v___y_833_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_811_);
lean_dec(v_declName_798_);
goto v___jp_808_;
}
v___jp_808_:
{
lean_object* v___x_809_; uint8_t v_tag_810_; 
v___x_809_ = lean_box(0);
v_tag_810_ = 0;
struct lean_results_1 _res = {v___x_809_, v_tag_810_};
return _res;
}
v___jp_812_:
{
lean_object* v___x_814_; size_t v_sz_815_; size_t v___x_816_; lean_object* v___y_817_; uint8_t v___y_818_; 
v___x_814_ = lean_box(0);
v_sz_815_ = lean_array_size(v___y_813_);
v___x_816_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__1(v_env_811_, v_declName_798_, v___y_813_, v_sz_815_, v___x_816_, v___x_814_, v___y_800_, v___y_801_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
v___y_817_ = _res.v0;
v___y_818_ = _res.v1;
}
lean_dec_ref(v___y_813_);
lean_dec_ref(v_env_811_);
if (v___y_818_ == 0)
{
uint8_t v_tag_819_; 
lean_dec(v___y_817_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v___x_814_, v_tag_819_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_817_, v___y_818_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0___boxed(lean_object* v_declName_851_, lean_object* v_isMeta_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_){
_start:
{
uint8_t v_isMeta_boxed_860_; lean_object* v_res_861_; 
v_isMeta_boxed_860_ = lean_unbox(v_isMeta_852_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0(v_declName_851_, v_isMeta_boxed_860_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_, v___y_858_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v___y_858_);
lean_dec_ref(v___y_857_);
lean_dec(v___y_856_);
lean_dec_ref(v___y_855_);
lean_dec(v___y_854_);
lean_dec_ref(v___y_853_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0(lean_object* v___x_862_, lean_object* v___x_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
lean_object* v___y_871_; uint8_t v___y_872_; 
{
struct lean_results_1 _res = l_Lean_Elab_realizeGlobalConstNoOverloadWithInfo(v___x_862_, v___x_863_, v___y_868_, v___y_869_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
if (v___y_872_ == 0)
{
uint8_t v___x_873_; lean_object* v___y_874_; uint8_t v___y_875_; 
v___x_873_ = 0;
lean_inc(v___y_871_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0(v___y_871_, v___x_873_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_, v___y_869_);
v___y_874_ = _res.v0;
v___y_875_ = _res.v1;
}
if (v___y_875_ == 0)
{
uint8_t v_tag_876_; 
lean_dec(v___y_874_);
v_tag_876_ = 0;
struct lean_results_1 _res = {v___y_871_, v_tag_876_};
return _res;
}
else
{
uint8_t v_tag_877_; 
lean_dec(v___y_871_);
v_tag_877_ = 1;
struct lean_results_1 _res = {v___y_874_, v_tag_877_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_871_, v___y_872_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0___boxed(lean_object* v___x_878_, lean_object* v___x_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_){
_start:
{
lean_object* v_res_887_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0(v___x_878_, v___x_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_);
v_res_887_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_887_, 0, _res.v0);
}
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
lean_dec_ref(v___y_882_);
lean_dec(v___y_881_);
lean_dec_ref(v___y_880_);
return v_res_887_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0(lean_object* v___y_888_, uint8_t v_isExporting_889_, lean_object* v___x_890_, lean_object* v___y_891_, lean_object* v___x_892_, lean_object* v_a_x3f_893_){
_start:
{
lean_object* v___x_895_; lean_object* v_env_896_; lean_object* v_nextMacroScope_897_; lean_object* v_ngen_898_; lean_object* v_auxDeclNGen_899_; lean_object* v_traceState_900_; lean_object* v_recordedDeps_901_; lean_object* v_messages_902_; lean_object* v_infoState_903_; lean_object* v_snapshotTasks_904_; lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_929_; 
v___x_895_ = lean_st_ref_take(v___y_888_);
v_env_896_ = lean_ctor_get(v___x_895_, 0);
v_nextMacroScope_897_ = lean_ctor_get(v___x_895_, 1);
v_ngen_898_ = lean_ctor_get(v___x_895_, 2);
v_auxDeclNGen_899_ = lean_ctor_get(v___x_895_, 3);
v_traceState_900_ = lean_ctor_get(v___x_895_, 4);
v_recordedDeps_901_ = lean_ctor_get(v___x_895_, 6);
v_messages_902_ = lean_ctor_get(v___x_895_, 7);
v_infoState_903_ = lean_ctor_get(v___x_895_, 8);
v_snapshotTasks_904_ = lean_ctor_get(v___x_895_, 9);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_929_ == 0)
{
lean_object* v_unused_930_; 
v_unused_930_ = lean_ctor_get(v___x_895_, 5);
lean_dec(v_unused_930_);
v___x_906_ = v___x_895_;
v_isShared_907_ = v_isSharedCheck_929_;
goto v_resetjp_905_;
}
else
{
lean_inc(v_snapshotTasks_904_);
lean_inc(v_infoState_903_);
lean_inc(v_messages_902_);
lean_inc(v_recordedDeps_901_);
lean_inc(v_traceState_900_);
lean_inc(v_auxDeclNGen_899_);
lean_inc(v_ngen_898_);
lean_inc(v_nextMacroScope_897_);
lean_inc(v_env_896_);
lean_dec(v___x_895_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_929_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_908_; lean_object* v___x_910_; 
v___x_908_ = l_Lean_Environment_setExporting(v_env_896_, v_isExporting_889_);
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 5, v___x_890_);
lean_ctor_set(v___x_906_, 0, v___x_908_);
v___x_910_ = v___x_906_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_908_);
lean_ctor_set(v_reuseFailAlloc_928_, 1, v_nextMacroScope_897_);
lean_ctor_set(v_reuseFailAlloc_928_, 2, v_ngen_898_);
lean_ctor_set(v_reuseFailAlloc_928_, 3, v_auxDeclNGen_899_);
lean_ctor_set(v_reuseFailAlloc_928_, 4, v_traceState_900_);
lean_ctor_set(v_reuseFailAlloc_928_, 5, v___x_890_);
lean_ctor_set(v_reuseFailAlloc_928_, 6, v_recordedDeps_901_);
lean_ctor_set(v_reuseFailAlloc_928_, 7, v_messages_902_);
lean_ctor_set(v_reuseFailAlloc_928_, 8, v_infoState_903_);
lean_ctor_set(v_reuseFailAlloc_928_, 9, v_snapshotTasks_904_);
v___x_910_ = v_reuseFailAlloc_928_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v_mctx_913_; lean_object* v_zetaDeltaFVarIds_914_; lean_object* v_postponed_915_; lean_object* v_diag_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_926_; 
v___x_911_ = lean_st_ref_put(v___y_888_, v___x_910_);
v___x_912_ = lean_st_ref_take(v___y_891_);
v_mctx_913_ = lean_ctor_get(v___x_912_, 0);
v_zetaDeltaFVarIds_914_ = lean_ctor_get(v___x_912_, 2);
v_postponed_915_ = lean_ctor_get(v___x_912_, 3);
v_diag_916_ = lean_ctor_get(v___x_912_, 4);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_912_);
if (v_isSharedCheck_926_ == 0)
{
lean_object* v_unused_927_; 
v_unused_927_ = lean_ctor_get(v___x_912_, 1);
lean_dec(v_unused_927_);
v___x_918_ = v___x_912_;
v_isShared_919_ = v_isSharedCheck_926_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_diag_916_);
lean_inc(v_postponed_915_);
lean_inc(v_zetaDeltaFVarIds_914_);
lean_inc(v_mctx_913_);
lean_dec(v___x_912_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_926_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_922_; 
v___x_920_ = lean_box(0);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 1, v___x_892_);
v___x_922_ = v___x_918_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_mctx_913_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v___x_892_);
lean_ctor_set(v_reuseFailAlloc_925_, 2, v_zetaDeltaFVarIds_914_);
lean_ctor_set(v_reuseFailAlloc_925_, 3, v_postponed_915_);
lean_ctor_set(v_reuseFailAlloc_925_, 4, v_diag_916_);
v___x_922_ = v_reuseFailAlloc_925_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
lean_object* v___x_923_; uint8_t v_tag_924_; 
v___x_923_ = lean_st_ref_put(v___y_891_, v___x_922_);
v_tag_924_ = 0;
struct lean_results_1 _res = {v___x_920_, v_tag_924_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0___boxed(lean_object* v___y_931_, lean_object* v_isExporting_932_, lean_object* v___x_933_, lean_object* v___y_934_, lean_object* v___x_935_, lean_object* v_a_x3f_936_, lean_object* v___y_937_){
_start:
{
uint8_t v_isExporting_boxed_938_; lean_object* v_res_939_; 
v_isExporting_boxed_938_ = lean_unbox(v_isExporting_932_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0(v___y_931_, v_isExporting_boxed_938_, v___x_933_, v___y_934_, v___x_935_, v_a_x3f_936_);
v_res_939_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_939_, 0, _res.v0);
}
lean_dec(v_a_x3f_936_);
lean_dec(v___y_934_);
lean_dec(v___y_931_);
return v_res_939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg(lean_object* v_x_940_, uint8_t v_isExporting_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___x_949_; lean_object* v_env_950_; lean_object* v___x_951_; uint8_t v_isModule_952_; 
v___x_949_ = lean_st_ref_get(v___y_947_);
v_env_950_ = lean_ctor_get(v___x_949_, 0);
lean_inc_ref(v_env_950_);
lean_dec(v___x_949_);
v___x_951_ = l_Lean_Environment_header(v_env_950_);
v_isModule_952_ = lean_ctor_get_uint8(v___x_951_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_951_);
if (v_isModule_952_ == 0)
{
lean_object* v___x_953_; 
lean_dec_ref(v_env_950_);
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
v___x_953_ = lean_apply_7(v_x_940_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_953_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_953_);
lean_dec_ref(v___x_953_);
return _res;
}
else
{
uint8_t v_isExporting_954_; 
v_isExporting_954_ = lean_ctor_get_uint8(v_env_950_, sizeof(void*)*13);
lean_dec_ref(v_env_950_);
if (v_isExporting_941_ == 0)
{
if (v_isExporting_954_ == 0)
{
lean_object* v___x_1009_; 
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
v___x_1009_ = lean_apply_7(v_x_940_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1009_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1009_);
lean_dec_ref(v___x_1009_);
return _res;
}
else
{
goto v___jp_955_;
}
}
else
{
if (v_isExporting_954_ == 0)
{
goto v___jp_955_;
}
else
{
lean_object* v___x_1010_; 
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
v___x_1010_ = lean_apply_7(v_x_940_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1010_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1010_);
lean_dec_ref(v___x_1010_);
return _res;
}
}
v___jp_955_:
{
lean_object* v___x_956_; lean_object* v_env_957_; lean_object* v_nextMacroScope_958_; lean_object* v_ngen_959_; lean_object* v_auxDeclNGen_960_; lean_object* v_traceState_961_; lean_object* v_recordedDeps_962_; lean_object* v_messages_963_; lean_object* v_infoState_964_; lean_object* v_snapshotTasks_965_; lean_object* v___x_967_; uint8_t v_isShared_968_; uint8_t v_isSharedCheck_1007_; 
v___x_956_ = lean_st_ref_take(v___y_947_);
v_env_957_ = lean_ctor_get(v___x_956_, 0);
v_nextMacroScope_958_ = lean_ctor_get(v___x_956_, 1);
v_ngen_959_ = lean_ctor_get(v___x_956_, 2);
v_auxDeclNGen_960_ = lean_ctor_get(v___x_956_, 3);
v_traceState_961_ = lean_ctor_get(v___x_956_, 4);
v_recordedDeps_962_ = lean_ctor_get(v___x_956_, 6);
v_messages_963_ = lean_ctor_get(v___x_956_, 7);
v_infoState_964_ = lean_ctor_get(v___x_956_, 8);
v_snapshotTasks_965_ = lean_ctor_get(v___x_956_, 9);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; 
v_unused_1008_ = lean_ctor_get(v___x_956_, 5);
lean_dec(v_unused_1008_);
v___x_967_ = v___x_956_;
v_isShared_968_ = v_isSharedCheck_1007_;
goto v_resetjp_966_;
}
else
{
lean_inc(v_snapshotTasks_965_);
lean_inc(v_infoState_964_);
lean_inc(v_messages_963_);
lean_inc(v_recordedDeps_962_);
lean_inc(v_traceState_961_);
lean_inc(v_auxDeclNGen_960_);
lean_inc(v_ngen_959_);
lean_inc(v_nextMacroScope_958_);
lean_inc(v_env_957_);
lean_dec(v___x_956_);
v___x_967_ = lean_box(0);
v_isShared_968_ = v_isSharedCheck_1007_;
goto v_resetjp_966_;
}
v_resetjp_966_:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_972_; 
v___x_969_ = l_Lean_Environment_setExporting(v_env_957_, v_isExporting_941_);
v___x_970_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__1);
if (v_isShared_968_ == 0)
{
lean_ctor_set(v___x_967_, 5, v___x_970_);
lean_ctor_set(v___x_967_, 0, v___x_969_);
v___x_972_ = v___x_967_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v___x_969_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_nextMacroScope_958_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_ngen_959_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v_auxDeclNGen_960_);
lean_ctor_set(v_reuseFailAlloc_1006_, 4, v_traceState_961_);
lean_ctor_set(v_reuseFailAlloc_1006_, 5, v___x_970_);
lean_ctor_set(v_reuseFailAlloc_1006_, 6, v_recordedDeps_962_);
lean_ctor_set(v_reuseFailAlloc_1006_, 7, v_messages_963_);
lean_ctor_set(v_reuseFailAlloc_1006_, 8, v_infoState_964_);
lean_ctor_set(v_reuseFailAlloc_1006_, 9, v_snapshotTasks_965_);
v___x_972_ = v_reuseFailAlloc_1006_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v_mctx_975_; lean_object* v_zetaDeltaFVarIds_976_; lean_object* v_postponed_977_; lean_object* v_diag_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_1004_; 
v___x_973_ = lean_st_ref_put(v___y_947_, v___x_972_);
v___x_974_ = lean_st_ref_take(v___y_945_);
v_mctx_975_ = lean_ctor_get(v___x_974_, 0);
v_zetaDeltaFVarIds_976_ = lean_ctor_get(v___x_974_, 2);
v_postponed_977_ = lean_ctor_get(v___x_974_, 3);
v_diag_978_ = lean_ctor_get(v___x_974_, 4);
v_isSharedCheck_1004_ = !lean_is_exclusive(v___x_974_);
if (v_isSharedCheck_1004_ == 0)
{
lean_object* v_unused_1005_; 
v_unused_1005_ = lean_ctor_get(v___x_974_, 1);
lean_dec(v_unused_1005_);
v___x_980_ = v___x_974_;
v_isShared_981_ = v_isSharedCheck_1004_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_diag_978_);
lean_inc(v_postponed_977_);
lean_inc(v_zetaDeltaFVarIds_976_);
lean_inc(v_mctx_975_);
lean_dec(v___x_974_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_1004_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v___x_982_; lean_object* v___x_984_; 
v___x_982_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__7);
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 1, v___x_982_);
v___x_984_ = v___x_980_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v_mctx_975_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v___x_982_);
lean_ctor_set(v_reuseFailAlloc_1003_, 2, v_zetaDeltaFVarIds_976_);
lean_ctor_set(v_reuseFailAlloc_1003_, 3, v_postponed_977_);
lean_ctor_set(v_reuseFailAlloc_1003_, 4, v_diag_978_);
v___x_984_ = v_reuseFailAlloc_1003_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
lean_object* v___x_985_; lean_object* v_r_986_; 
v___x_985_ = lean_st_ref_put(v___y_945_, v___x_984_);
lean_inc(v___y_947_);
lean_inc_ref(v___y_946_);
lean_inc(v___y_945_);
lean_inc_ref(v___y_944_);
lean_inc(v___y_943_);
lean_inc_ref(v___y_942_);
v_r_986_ = lean_apply_7(v_x_940_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, lean_box(0));
if (lean_ptr_tag(v_r_986_) == 0)
{
lean_object* v_a_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_997_; 
v_a_987_ = lean_ctor_get(v_r_986_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v_r_986_);
if (v_isSharedCheck_997_ == 0)
{
v___x_989_ = v_r_986_;
v_isShared_990_ = v_isSharedCheck_997_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_a_987_);
lean_dec(v_r_986_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_997_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_992_; 
lean_inc(v_a_987_);
if (v_isShared_990_ == 0)
{
lean_ctor_set_tag(v___x_989_, 1);
v___x_992_ = v___x_989_;
goto v_reusejp_991_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_a_987_);
v___x_992_ = v_reuseFailAlloc_996_;
goto v_reusejp_991_;
}
v_reusejp_991_:
{
lean_object* v___y_993_; uint8_t v___y_994_; uint8_t v_tag_995_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0(v___y_947_, v_isExporting_954_, v___x_970_, v___y_945_, v___x_982_, v___x_992_);
v___y_993_ = _res.v0;
v___y_994_ = _res.v1;
}
lean_dec_ref(v___x_992_);
lean_dec(v___y_993_);
v_tag_995_ = 0;
struct lean_results_1 _res = {v_a_987_, v_tag_995_};
return _res;
}
}
}
else
{
lean_object* v_a_998_; lean_object* v___x_999_; lean_object* v___y_1000_; uint8_t v___y_1001_; uint8_t v_tag_1002_; 
v_a_998_ = lean_ctor_get(v_r_986_, 0);
lean_inc(v_a_998_);
lean_dec_ref_known(v_r_986_, 1);
v___x_999_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___lam__0(v___y_947_, v_isExporting_954_, v___x_970_, v___y_945_, v___x_982_, v___x_999_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
lean_dec(v___y_1000_);
v_tag_1002_ = 1;
struct lean_results_1 _res = {v_a_998_, v_tag_1002_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg___boxed(lean_object* v_x_1011_, lean_object* v_isExporting_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_){
_start:
{
uint8_t v_isExporting_boxed_1020_; lean_object* v_res_1021_; 
v_isExporting_boxed_1020_ = lean_unbox(v_isExporting_1012_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg(v_x_1011_, v_isExporting_boxed_1020_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v_res_1021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1021_, 0, _res.v0);
}
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec_ref(v___y_1015_);
lean_dec(v___y_1014_);
lean_dec_ref(v___y_1013_);
return v_res_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg(lean_object* v_x_1022_, uint8_t v_when_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
if (v_when_1023_ == 0)
{
lean_object* v___x_1031_; 
lean_inc(v___y_1029_);
lean_inc_ref(v___y_1028_);
lean_inc(v___y_1027_);
lean_inc_ref(v___y_1026_);
lean_inc(v___y_1025_);
lean_inc_ref(v___y_1024_);
v___x_1031_ = lean_apply_7(v_x_1022_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1031_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1031_);
lean_dec_ref(v___x_1031_);
return _res;
}
else
{
uint8_t v___x_1032_; 
v___x_1032_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg(v_x_1022_, v___x_1032_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg___boxed(lean_object* v_x_1035_, lean_object* v_when_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_){
_start:
{
uint8_t v_when_boxed_1044_; lean_object* v_res_1045_; 
v_when_boxed_1044_ = lean_unbox(v_when_1036_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg(v_x_1035_, v_when_boxed_1044_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1(lean_object* v___x_1047_, lean_object* v___x_1048_, lean_object* v_____r_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1057_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__13));
v___x_1058_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__14));
v___x_1059_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___closed__0));
v___x_1060_ = l_Lean_Name_mkStr4(v___x_1047_, v___x_1057_, v___x_1058_, v___x_1059_);
lean_inc(v___x_1048_);
v___x_1061_ = l_Lean_Syntax_isOfKind(v___x_1048_, v___x_1060_);
lean_dec(v___x_1060_);
if (v___x_1061_ == 0)
{
lean_dec(v___x_1048_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
}
else
{
lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___f_1067_; 
v___x_1064_ = lean_unsigned_to_nat(2u);
v___x_1065_ = l_Lean_Syntax_getArg(v___x_1048_, v___x_1064_);
lean_dec(v___x_1048_);
v___x_1066_ = lean_box(0);
v___f_1067_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1067_, 0, v___x_1065_);
lean_closure_set(v___f_1067_, 1, v___x_1066_);
return l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg(v___f_1067_, v___x_1061_, v___y_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1___boxed(lean_object* v___x_1070_, lean_object* v___x_1071_, lean_object* v_____r_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1(v___x_1070_, v___x_1071_, v_____r_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
return v_res_1080_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1085_ = lean_box(0);
v___x_1086_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1));
v___x_1087_ = l_Lean_mkConst(v___x_1086_, v___x_1085_);
return v___x_1087_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3(void){
_start:
{
lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1088_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2);
v___x_1089_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1088_);
return v___x_1089_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx(lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_toCold_1104_; lean_object* v_currRecDepth_1105_; lean_object* v_ref_1106_; uint16_t v_optionFlags_1107_; uint8_t v_suppressElabErrors_1108_; uint8_t v_checkDeprecated_1109_; uint8_t v_isRecordingDeps_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v_a_1114_; lean_object* v___y_1129_; lean_object* v___x_1133_; lean_object* v_ref_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; uint8_t v___x_1137_; 
v_toCold_1104_ = lean_ctor_get(v_a_1101_, 0);
v_currRecDepth_1105_ = lean_ctor_get(v_a_1101_, 1);
v_ref_1106_ = lean_ctor_get(v_a_1101_, 2);
v_optionFlags_1107_ = lean_ctor_get_uint16(v_a_1101_, sizeof(void*)*3);
v_suppressElabErrors_1108_ = lean_ctor_get_uint8(v_a_1101_, sizeof(void*)*3 + 2);
v_checkDeprecated_1109_ = lean_ctor_get_uint8(v_a_1101_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1110_ = lean_ctor_get_uint8(v_a_1101_, sizeof(void*)*3 + 4);
v___x_1111_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__12));
v___x_1112_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3);
lean_inc(v_a_1096_);
v___x_1133_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_a_1096_);
v_ref_1134_ = l_Lean_replaceRef(v_a_1096_, v_ref_1106_);
lean_inc(v_currRecDepth_1105_);
lean_inc_ref(v_toCold_1104_);
v___x_1135_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1135_, 0, v_toCold_1104_);
lean_ctor_set(v___x_1135_, 1, v_currRecDepth_1105_);
lean_ctor_set(v___x_1135_, 2, v_ref_1134_);
lean_ctor_set_uint16(v___x_1135_, sizeof(void*)*3, v_optionFlags_1107_);
lean_ctor_set_uint8(v___x_1135_, sizeof(void*)*3 + 2, v_suppressElabErrors_1108_);
lean_ctor_set_uint8(v___x_1135_, sizeof(void*)*3 + 3, v_checkDeprecated_1109_);
lean_ctor_set_uint8(v___x_1135_, sizeof(void*)*3 + 4, v_isRecordingDeps_1110_);
v___x_1136_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__5));
lean_inc(v___x_1133_);
v___x_1137_ = l_Lean_Syntax_isOfKind(v___x_1133_, v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___x_1138_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1(v___x_1111_, v___x_1133_, v___x_1138_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v___x_1135_, v_a_1102_);
v___x_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1139_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1135_, 3);
v___y_1129_ = v___x_1139_;
goto v___jp_1128_;
}
else
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; 
v___x_1140_ = lean_unsigned_to_nat(0u);
v___x_1141_ = l_Lean_Syntax_getArg(v___x_1133_, v___x_1140_);
v___x_1142_ = l_Lean_Syntax_isNameLit_x3f(v___x_1141_);
lean_dec(v___x_1141_);
if (lean_obj_tag(v___x_1142_) == 1)
{
lean_object* v_val_1143_; 
lean_dec_ref_known(v___x_1135_, 3);
lean_dec(v___x_1133_);
v_val_1143_ = lean_ctor_get(v___x_1142_, 0);
lean_inc(v_val_1143_);
lean_dec_ref_known(v___x_1142_, 1);
v_a_1114_ = v_val_1143_;
goto v___jp_1113_;
}
else
{
lean_object* v___x_1144_; lean_object* v___x_1145_; 
lean_dec(v___x_1142_);
v___x_1144_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___lam__1(v___x_1111_, v___x_1133_, v___x_1144_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v___x_1135_, v_a_1102_);
v___x_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1145_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1135_, 3);
v___y_1129_ = v___x_1145_;
goto v___jp_1128_;
}
}
v___jp_1113_:
{
lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v_infoState_1118_; uint8_t v_enabled_1119_; 
lean_inc(v_a_1114_);
v___x_1115_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_a_1114_);
lean_inc_ref(v___x_1115_);
v___x_1116_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1116_, 0, v_a_1114_);
lean_ctor_set(v___x_1116_, 1, v___x_1115_);
v___x_1117_ = lean_st_ref_get(v_a_1102_);
v_infoState_1118_ = lean_ctor_get(v___x_1117_, 8);
lean_inc_ref(v_infoState_1118_);
lean_dec(v___x_1117_);
v_enabled_1119_ = lean_ctor_get_uint8(v_infoState_1118_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1118_);
if (v_enabled_1119_ == 0)
{
uint8_t v_tag_1120_; 
lean_dec_ref(v___x_1115_);
lean_dec(v_a_1096_);
v_tag_1120_ = 0;
struct lean_results_1 _res = {v___x_1116_, v_tag_1120_};
return _res;
}
else
{
lean_object* v___x_1121_; lean_object* v___x_1122_; uint8_t v___x_1123_; lean_object* v___y_1124_; uint8_t v___y_1125_; 
v___x_1121_ = lean_box(0);
v___x_1122_ = lean_box(0);
v___x_1123_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_a_1096_, v___x_1115_, v___x_1112_, v___x_1121_, v___x_1122_, v___x_1123_, v___x_1123_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
v___y_1124_ = _res.v0;
v___y_1125_ = _res.v1;
}
if (v___y_1125_ == 0)
{
uint8_t v_tag_1126_; 
lean_dec(v___y_1124_);
v_tag_1126_ = 0;
struct lean_results_1 _res = {v___x_1116_, v_tag_1126_};
return _res;
}
else
{
uint8_t v_tag_1127_; 
lean_dec_ref_known(v___x_1116_, 2);
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___y_1124_, v_tag_1127_};
return _res;
}
}
}
v___jp_1128_:
{
if (lean_ptr_tag(v___y_1129_) == 0)
{
lean_object* v_a_1130_; 
v_a_1130_ = lean_ctor_get(v___y_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___y_1129_, 1);
v_a_1114_ = v_a_1130_;
goto v___jp_1113_;
}
else
{
lean_object* v_a_1131_; uint8_t v_tag_1132_; 
lean_dec(v_a_1096_);
v_a_1131_ = lean_ctor_get(v___y_1129_, 0);
lean_inc(v_a_1131_);
lean_dec_ref_known(v___y_1129_, 1);
v_tag_1132_ = 1;
struct lean_results_1 _res = {v_a_1131_, v_tag_1132_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___boxed(lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v_res_1154_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx(v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_);
v_res_1154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1154_, 0, _res.v0);
}
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec_ref(v_a_1147_);
return v_res_1154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1(lean_object* v_00_u03b1_1155_, lean_object* v_x_1156_, uint8_t v_when_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___redArg(v_x_1156_, v_when_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1___boxed(lean_object* v_00_u03b1_1167_, lean_object* v_x_1168_, lean_object* v_when_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_){
_start:
{
uint8_t v_when_boxed_1177_; lean_object* v_res_1178_; 
v_when_boxed_1177_ = lean_unbox(v_when_1169_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1(v_00_u03b1_1167_, v_x_1168_, v_when_boxed_1177_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_, v___y_1175_);
v_res_1178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1178_, 0, _res.v0);
}
lean_dec(v___y_1175_);
lean_dec_ref(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
return v_res_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_1179_){
_start:
{
lean_object* v___x_1180_; 
v___x_1180_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__5);
return v___x_1180_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2(lean_object* v_00_u03b2_1181_, lean_object* v_m_1182_, lean_object* v_a_1183_){
_start:
{
lean_object* v___x_1184_; 
v___x_1184_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___redArg(v_m_1182_, v_a_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1185_, lean_object* v_m_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v_res_1188_; 
v_res_1188_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2(v_00_u03b2_1185_, v_m_1186_, v_a_1187_);
lean_dec(v_a_1187_);
lean_dec_ref(v_m_1186_);
return v_res_1188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4(lean_object* v_00_u03b1_1189_, lean_object* v_x_1190_, uint8_t v_isExporting_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___redArg(v_x_1190_, v_isExporting_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1201_, lean_object* v_x_1202_, lean_object* v_isExporting_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_){
_start:
{
uint8_t v_isExporting_boxed_1211_; lean_object* v_res_1212_; 
v_isExporting_boxed_1211_ = lean_unbox(v_isExporting_1203_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__1_spec__4(v_00_u03b1_1201_, v_x_1202_, v_isExporting_boxed_1211_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_, v___y_1209_);
v_res_1212_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1212_, 0, _res.v0);
}
lean_dec(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v___y_1207_);
lean_dec_ref(v___y_1206_);
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
return v_res_1212_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1213_, lean_object* v_x_1214_, lean_object* v_x_1215_){
_start:
{
uint8_t v___x_1216_; 
v___x_1216_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___redArg(v_x_1214_, v_x_1215_);
return v___x_1216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1217_, lean_object* v_x_1218_, lean_object* v_x_1219_){
_start:
{
uint8_t v_res_1220_; lean_object* v_r_1221_; 
v_res_1220_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1(v_00_u03b2_1217_, v_x_1218_, v_x_1219_);
lean_dec_ref(v_x_1219_);
lean_dec_ref(v_x_1218_);
v_r_1221_ = lean_box(v_res_1220_);
return v_r_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_1222_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v___dummy_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2___redArg();
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1228_){
_start:
{
lean_object* v___x_1229_; 
v___x_1229_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0___closed__2);
return v___x_1229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4(lean_object* v_cls_1230_, lean_object* v_msg_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___redArg(v_cls_1230_, v_msg_1231_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4___boxed(lean_object* v_cls_1241_, lean_object* v_msg_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4(v_cls_1241_, v_msg_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
return v_res_1250_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7(lean_object* v_00_u03b2_1251_, lean_object* v_a_1252_, lean_object* v_x_1253_){
_start:
{
lean_object* v___x_1254_; 
v___x_1254_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___redArg(v_a_1252_, v_x_1253_);
return v___x_1254_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7___boxed(lean_object* v_00_u03b2_1255_, lean_object* v_a_1256_, lean_object* v_x_1257_){
_start:
{
lean_object* v_res_1258_; 
v_res_1258_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__2_spec__7(v_00_u03b2_1255_, v_a_1256_, v_x_1257_);
lean_dec(v_x_1257_);
lean_dec(v_a_1256_);
return v_res_1258_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1259_, lean_object* v_x_1260_, size_t v_x_1261_, lean_object* v_x_1262_){
_start:
{
uint8_t v___x_1263_; 
v___x_1263_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1260_, v_x_1261_, v_x_1262_);
return v___x_1263_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1264_, lean_object* v_x_1265_, lean_object* v_x_1266_, lean_object* v_x_1267_){
_start:
{
size_t v_x_11286__boxed_1268_; uint8_t v_res_1269_; lean_object* v_r_1270_; 
v_x_11286__boxed_1268_ = lean_unbox_usize(v_x_1266_);
lean_dec(v_x_1266_);
v_res_1269_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1264_, v_x_1265_, v_x_11286__boxed_1268_, v_x_1267_);
lean_dec_ref(v_x_1267_);
lean_dec_ref(v_x_1265_);
v_r_1270_ = lean_box(v_res_1269_);
return v_r_1270_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_1271_, lean_object* v_keys_1272_, lean_object* v_vals_1273_, lean_object* v_heq_1274_, lean_object* v_k_1275_, uint8_t v_miss_1276_, size_t v_i_1277_){
_start:
{
uint8_t v___x_1278_; 
v___x_1278_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_keys_1272_, v_k_1275_, v_miss_1276_, v_i_1277_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8___boxed(lean_object* v_00_u03b2_1279_, lean_object* v_keys_1280_, lean_object* v_vals_1281_, lean_object* v_heq_1282_, lean_object* v_k_1283_, lean_object* v_miss_1284_, lean_object* v_i_1285_){
_start:
{
uint8_t v_miss_boxed_1286_; size_t v_i_boxed_1287_; uint8_t v_res_1288_; lean_object* v_r_1289_; 
v_miss_boxed_1286_ = lean_unbox(v_miss_1284_);
v_i_boxed_1287_ = lean_unbox_usize(v_i_1285_);
lean_dec(v_i_1285_);
v_res_1288_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__1_spec__3_spec__8(v_00_u03b2_1279_, v_keys_1280_, v_vals_1281_, v_heq_1282_, v_k_1283_, v_miss_boxed_1286_, v_i_boxed_1287_);
lean_dec_ref(v_k_1283_);
lean_dec_ref(v_vals_1281_);
lean_dec_ref(v_keys_1280_);
v_r_1289_ = lean_box(v_res_1288_);
return v_r_1289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(lean_object* v_ev_1291_, lean_object* v___x_1292_, lean_object* v___x_1293_, lean_object* v_typeExpr_1294_, lean_object* v_stx_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v___x_1303_; 
lean_inc(v___y_1301_);
lean_inc_ref(v___y_1300_);
lean_inc(v___y_1299_);
lean_inc_ref(v___y_1298_);
lean_inc(v___y_1297_);
lean_inc_ref(v___y_1296_);
v___x_1303_ = lean_apply_8(v_ev_1291_, v_stx_1295_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, lean_box(0));
if (lean_ptr_tag(v___x_1303_) == 0)
{
lean_object* v_a_1304_; lean_object* v___x_1306_; uint8_t v_isShared_1307_; uint8_t v_isSharedCheck_1325_; 
v_a_1304_ = lean_ctor_get(v___x_1303_, 0);
v_isSharedCheck_1325_ = !lean_is_exclusive(v___x_1303_);
if (v_isSharedCheck_1325_ == 0)
{
v___x_1306_ = v___x_1303_;
v_isShared_1307_ = v_isSharedCheck_1325_;
goto v_resetjp_1305_;
}
else
{
lean_inc(v_a_1304_);
lean_dec(v___x_1303_);
v___x_1306_ = lean_box(0);
v_isShared_1307_ = v_isSharedCheck_1325_;
goto v_resetjp_1305_;
}
v_resetjp_1305_:
{
lean_object* v_fst_1308_; lean_object* v_snd_1309_; lean_object* v___x_1311_; uint8_t v_isShared_1312_; uint8_t v_isSharedCheck_1324_; 
v_fst_1308_ = lean_ctor_get(v_a_1304_, 0);
v_snd_1309_ = lean_ctor_get(v_a_1304_, 1);
v_isSharedCheck_1324_ = !lean_is_exclusive(v_a_1304_);
if (v_isSharedCheck_1324_ == 0)
{
v___x_1311_ = v_a_1304_;
v_isShared_1312_ = v_isSharedCheck_1324_;
goto v_resetjp_1310_;
}
else
{
lean_inc(v_snd_1309_);
lean_inc(v_fst_1308_);
lean_dec(v_a_1304_);
v___x_1311_ = lean_box(0);
v_isShared_1312_ = v_isSharedCheck_1324_;
goto v_resetjp_1310_;
}
v_resetjp_1310_:
{
lean_object* v___x_1314_; 
if (v_isShared_1307_ == 0)
{
lean_ctor_set_tag(v___x_1306_, 1);
lean_ctor_set(v___x_1306_, 0, v_fst_1308_);
v___x_1314_ = v___x_1306_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1323_; 
v_reuseFailAlloc_1323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1323_, 0, v_fst_1308_);
v___x_1314_ = v_reuseFailAlloc_1323_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; lean_object* v___x_1318_; lean_object* v___x_1320_; 
v___x_1315_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___closed__0));
v___x_1316_ = l_Lean_Name_mkStr2(v___x_1292_, v___x_1315_);
v___x_1317_ = l_Lean_Expr_const___override(v___x_1316_, v___x_1293_);
v___x_1318_ = l_Lean_mkAppB(v___x_1317_, v_typeExpr_1294_, v_snd_1309_);
if (v_isShared_1312_ == 0)
{
lean_ctor_set(v___x_1311_, 1, v___x_1318_);
lean_ctor_set(v___x_1311_, 0, v___x_1314_);
v___x_1320_ = v___x_1311_;
goto v_reusejp_1319_;
}
else
{
lean_object* v_reuseFailAlloc_1322_; 
v_reuseFailAlloc_1322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1322_, 0, v___x_1314_);
lean_ctor_set(v_reuseFailAlloc_1322_, 1, v___x_1318_);
v___x_1320_ = v_reuseFailAlloc_1322_;
goto v_reusejp_1319_;
}
v_reusejp_1319_:
{
uint8_t v_tag_1321_; 
v_tag_1321_ = 0;
struct lean_results_1 _res = {v___x_1320_, v_tag_1321_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_1326_; uint8_t v_tag_1327_; 
lean_dec_ref(v_typeExpr_1294_);
lean_dec(v___x_1293_);
lean_dec_ref(v___x_1292_);
v_a_1326_ = lean_ctor_get(v___x_1303_, 0);
lean_inc(v_a_1326_);
lean_dec_ref_known(v___x_1303_, 1);
v_tag_1327_ = 1;
struct lean_results_1 _res = {v_a_1326_, v_tag_1327_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0___boxed(lean_object* v_ev_1328_, lean_object* v___x_1329_, lean_object* v___x_1330_, lean_object* v_typeExpr_1331_, lean_object* v_stx_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v_res_1340_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1328_, v___x_1329_, v___x_1330_, v_typeExpr_1331_, v_stx_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_res_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1340_, 0, _res.v0);
}
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec(v___y_1334_);
lean_dec_ref(v___y_1333_);
return v_res_1340_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2(void){
_start:
{
lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; 
v___x_1344_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1345_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__1));
v___x_1346_ = l_Lean_Expr_const___override(v___x_1345_, v___x_1344_);
return v___x_1346_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9(void){
_start:
{
lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1362_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8));
v___x_1363_ = l_Lean_Expr_const___override(v___x_1362_, v___x_1361_);
return v___x_1363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg(lean_object* v_typeExpr_1364_, lean_object* v_ev_1365_, lean_object* v_stx_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v_a_1381_; lean_object* v_snd_1382_; lean_object* v___y_1395_; lean_object* v___x_1398_; lean_object* v___x_1399_; uint8_t v___x_1400_; 
v___x_1374_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__0));
v___x_1375_ = lean_unsigned_to_nat(0u);
v___x_1376_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1377_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2);
lean_inc_ref(v_typeExpr_1364_);
v___x_1378_ = l_Lean_Expr_app___override(v___x_1377_, v_typeExpr_1364_);
v___x_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
lean_inc(v_stx_1366_);
v___x_1398_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_1366_);
v___x_1399_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__4));
v___x_1400_ = l_Lean_Syntax_matchesIdent(v___x_1398_, v___x_1399_);
if (v___x_1400_ == 0)
{
lean_object* v_toCold_1401_; lean_object* v_currRecDepth_1402_; lean_object* v_ref_1403_; uint16_t v_optionFlags_1404_; uint8_t v_suppressElabErrors_1405_; uint8_t v_checkDeprecated_1406_; uint8_t v_isRecordingDeps_1407_; lean_object* v_ref_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; uint8_t v___x_1411_; 
v_toCold_1401_ = lean_ctor_get(v_a_1371_, 0);
v_currRecDepth_1402_ = lean_ctor_get(v_a_1371_, 1);
v_ref_1403_ = lean_ctor_get(v_a_1371_, 2);
v_optionFlags_1404_ = lean_ctor_get_uint16(v_a_1371_, sizeof(void*)*3);
v_suppressElabErrors_1405_ = lean_ctor_get_uint8(v_a_1371_, sizeof(void*)*3 + 2);
v_checkDeprecated_1406_ = lean_ctor_get_uint8(v_a_1371_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1407_ = lean_ctor_get_uint8(v_a_1371_, sizeof(void*)*3 + 4);
v_ref_1408_ = l_Lean_replaceRef(v_stx_1366_, v_ref_1403_);
lean_inc(v_currRecDepth_1402_);
lean_inc_ref(v_toCold_1401_);
v___x_1409_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1409_, 0, v_toCold_1401_);
lean_ctor_set(v___x_1409_, 1, v_currRecDepth_1402_);
lean_ctor_set(v___x_1409_, 2, v_ref_1408_);
lean_ctor_set_uint16(v___x_1409_, sizeof(void*)*3, v_optionFlags_1404_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*3 + 2, v_suppressElabErrors_1405_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*3 + 3, v_checkDeprecated_1406_);
lean_ctor_set_uint8(v___x_1409_, sizeof(void*)*3 + 4, v_isRecordingDeps_1407_);
v___x_1410_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__16));
lean_inc(v___x_1398_);
v___x_1411_ = l_Lean_Syntax_isOfKind(v___x_1398_, v___x_1410_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; uint8_t v___x_1413_; 
v___x_1412_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__6));
lean_inc(v___x_1398_);
v___x_1413_ = l_Lean_Syntax_isOfKind(v___x_1398_, v___x_1412_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1414_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1414_;
goto v___jp_1394_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; uint8_t v___x_1417_; 
v___x_1415_ = l_Lean_Syntax_getArg(v___x_1398_, v___x_1375_);
v___x_1416_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__7));
v___x_1417_ = l_Lean_Syntax_matchesIdent(v___x_1415_, v___x_1416_);
if (v___x_1417_ == 0)
{
uint8_t v___x_1418_; 
lean_inc(v___x_1415_);
v___x_1418_ = l_Lean_Syntax_isOfKind(v___x_1415_, v___x_1410_);
if (v___x_1418_ == 0)
{
lean_object* v___x_1419_; 
lean_dec(v___x_1415_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1419_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1419_;
goto v___jp_1394_;
}
else
{
lean_object* v___x_1420_; lean_object* v___x_1421_; uint8_t v___x_1422_; 
v___x_1420_ = lean_unsigned_to_nat(1u);
v___x_1421_ = l_Lean_Syntax_getArg(v___x_1415_, v___x_1420_);
lean_dec(v___x_1415_);
v___x_1422_ = l_Lean_Syntax_matchesIdent(v___x_1421_, v___x_1416_);
lean_dec(v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1423_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1423_;
goto v___jp_1394_;
}
else
{
lean_object* v___x_1424_; uint8_t v___x_1425_; 
v___x_1424_ = l_Lean_Syntax_getArg(v___x_1398_, v___x_1420_);
lean_inc(v___x_1424_);
v___x_1425_ = l_Lean_Syntax_matchesNull(v___x_1424_, v___x_1420_);
if (v___x_1425_ == 0)
{
lean_object* v___x_1426_; 
lean_dec(v___x_1424_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1426_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1426_;
goto v___jp_1394_;
}
else
{
lean_object* v_stx_1427_; lean_object* v___x_1428_; 
lean_dec(v___x_1398_);
v_stx_1427_ = l_Lean_Syntax_getArg(v___x_1424_, v___x_1375_);
lean_dec(v___x_1424_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v_stx_1427_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1428_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1428_;
goto v___jp_1394_;
}
}
}
}
else
{
lean_object* v___x_1429_; lean_object* v___x_1430_; uint8_t v___x_1431_; 
lean_dec(v___x_1415_);
v___x_1429_ = lean_unsigned_to_nat(1u);
v___x_1430_ = l_Lean_Syntax_getArg(v___x_1398_, v___x_1429_);
lean_inc(v___x_1430_);
v___x_1431_ = l_Lean_Syntax_matchesNull(v___x_1430_, v___x_1429_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; 
lean_dec(v___x_1430_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1432_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1432_;
goto v___jp_1394_;
}
else
{
lean_object* v_stx_1433_; lean_object* v___x_1434_; 
lean_dec(v___x_1398_);
v_stx_1433_ = l_Lean_Syntax_getArg(v___x_1430_, v___x_1375_);
lean_dec(v___x_1430_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v_stx_1433_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1434_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1434_;
goto v___jp_1394_;
}
}
}
}
else
{
lean_object* v___x_1435_; lean_object* v___x_1436_; uint8_t v___x_1437_; 
v___x_1435_ = lean_unsigned_to_nat(1u);
v___x_1436_ = l_Lean_Syntax_getArg(v___x_1398_, v___x_1435_);
v___x_1437_ = l_Lean_Syntax_matchesIdent(v___x_1436_, v___x_1399_);
lean_dec(v___x_1436_);
if (v___x_1437_ == 0)
{
lean_object* v___x_1438_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___lam__0(v_ev_1365_, v___x_1374_, v___x_1376_, v_typeExpr_1364_, v___x_1398_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v___x_1409_, v_a_1372_);
v___x_1438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1438_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1409_, 3);
v___y_1395_ = v___x_1438_;
goto v___jp_1394_;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
lean_dec_ref_known(v___x_1409_, 3);
lean_dec(v___x_1398_);
lean_dec_ref(v_ev_1365_);
v___x_1439_ = lean_box(0);
v___x_1440_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9);
v___x_1441_ = l_Lean_Expr_app___override(v___x_1440_, v_typeExpr_1364_);
lean_inc_ref(v___x_1441_);
v___x_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1439_);
lean_ctor_set(v___x_1442_, 1, v___x_1441_);
v_a_1381_ = v___x_1442_;
v_snd_1382_ = v___x_1441_;
goto v___jp_1380_;
}
}
}
else
{
lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_dec(v___x_1398_);
lean_dec_ref(v_ev_1365_);
v___x_1443_ = lean_box(0);
v___x_1444_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__9);
v___x_1445_ = l_Lean_Expr_app___override(v___x_1444_, v_typeExpr_1364_);
lean_inc_ref(v___x_1445_);
v___x_1446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1443_);
lean_ctor_set(v___x_1446_, 1, v___x_1445_);
v_a_1381_ = v___x_1446_;
v_snd_1382_ = v___x_1445_;
goto v___jp_1380_;
}
v___jp_1380_:
{
lean_object* v___x_1383_; lean_object* v_infoState_1384_; uint8_t v_enabled_1385_; 
v___x_1383_ = lean_st_ref_get(v_a_1372_);
v_infoState_1384_ = lean_ctor_get(v___x_1383_, 8);
lean_inc_ref(v_infoState_1384_);
lean_dec(v___x_1383_);
v_enabled_1385_ = lean_ctor_get_uint8(v_infoState_1384_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1384_);
if (v_enabled_1385_ == 0)
{
uint8_t v_tag_1386_; 
lean_dec_ref(v_snd_1382_);
lean_dec_ref_known(v___x_1379_, 1);
lean_dec(v_stx_1366_);
v_tag_1386_ = 0;
struct lean_results_1 _res = {v_a_1381_, v_tag_1386_};
return _res;
}
else
{
lean_object* v___x_1387_; lean_object* v___x_1388_; uint8_t v___x_1389_; lean_object* v___y_1390_; uint8_t v___y_1391_; 
v___x_1387_ = lean_box(0);
v___x_1388_ = lean_box(0);
v___x_1389_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_1366_, v_snd_1382_, v___x_1379_, v___x_1387_, v___x_1388_, v___x_1389_, v___x_1389_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, v_a_1371_, v_a_1372_);
v___y_1390_ = _res.v0;
v___y_1391_ = _res.v1;
}
if (v___y_1391_ == 0)
{
uint8_t v_tag_1392_; 
lean_dec(v___y_1390_);
v_tag_1392_ = 0;
struct lean_results_1 _res = {v_a_1381_, v_tag_1392_};
return _res;
}
else
{
uint8_t v_tag_1393_; 
lean_dec_ref(v_a_1381_);
v_tag_1393_ = 1;
struct lean_results_1 _res = {v___y_1390_, v_tag_1393_};
return _res;
}
}
}
v___jp_1394_:
{
if (lean_ptr_tag(v___y_1395_) == 0)
{
lean_object* v_a_1396_; lean_object* v_snd_1397_; 
v_a_1396_ = lean_ctor_get(v___y_1395_, 0);
lean_inc(v_a_1396_);
lean_dec_ref_known(v___y_1395_, 1);
v_snd_1397_ = lean_ctor_get(v_a_1396_, 1);
lean_inc(v_snd_1397_);
v_a_1381_ = v_a_1396_;
v_snd_1382_ = v_snd_1397_;
goto v___jp_1380_;
}
else
{
lean_dec_ref_known(v___x_1379_, 1);
lean_dec(v_stx_1366_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1395_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1395_);
lean_dec_ref(v___y_1395_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___boxed(lean_object* v_typeExpr_1447_, lean_object* v_ev_1448_, lean_object* v_stx_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_, lean_object* v_a_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg(v_typeExpr_1447_, v_ev_1448_, v_stx_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_, v_a_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v_a_1455_);
lean_dec_ref(v_a_1454_);
lean_dec(v_a_1453_);
lean_dec_ref(v_a_1452_);
lean_dec(v_a_1451_);
lean_dec_ref(v_a_1450_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx(lean_object* v_00_u03b1_1458_, lean_object* v_typeExpr_1459_, lean_object* v_ev_1460_, lean_object* v_stx_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg(v_typeExpr_1459_, v_ev_1460_, v_stx_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___boxed(lean_object* v_00_u03b1_1471_, lean_object* v_typeExpr_1472_, lean_object* v_ev_1473_, lean_object* v_stx_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx(v_00_u03b1_1471_, v_typeExpr_1472_, v_ev_1473_, v_stx_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
lean_dec(v_a_1478_);
lean_dec_ref(v_a_1477_);
lean_dec(v_a_1476_);
lean_dec_ref(v_a_1475_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3(uint8_t v___x_1483_, lean_object* v_as_1484_, size_t v_i_1485_, size_t v_stop_1486_, lean_object* v_b_1487_){
_start:
{
lean_object* v___y_1489_; uint8_t v___x_1493_; 
v___x_1493_ = lean_usize_dec_eq(v_i_1485_, v_stop_1486_);
if (v___x_1493_ == 0)
{
lean_object* v_fst_1494_; uint8_t v___x_1495_; 
v_fst_1494_ = lean_ctor_get(v_b_1487_, 0);
v___x_1495_ = lean_unbox(v_fst_1494_);
if (v___x_1495_ == 0)
{
lean_object* v_snd_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1504_; 
v_snd_1496_ = lean_ctor_get(v_b_1487_, 1);
v_isSharedCheck_1504_ = !lean_is_exclusive(v_b_1487_);
if (v_isSharedCheck_1504_ == 0)
{
lean_object* v_unused_1505_; 
v_unused_1505_ = lean_ctor_get(v_b_1487_, 0);
lean_dec(v_unused_1505_);
v___x_1498_ = v_b_1487_;
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_snd_1496_);
lean_dec(v_b_1487_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1500_; lean_object* v___x_1502_; 
v___x_1500_ = lean_box(v___x_1483_);
if (v_isShared_1499_ == 0)
{
lean_ctor_set(v___x_1498_, 0, v___x_1500_);
v___x_1502_ = v___x_1498_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1500_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_snd_1496_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
v___y_1489_ = v___x_1502_;
goto v___jp_1488_;
}
}
}
else
{
lean_object* v_snd_1506_; lean_object* v___x_1508_; uint8_t v_isShared_1509_; uint8_t v_isSharedCheck_1516_; 
v_snd_1506_ = lean_ctor_get(v_b_1487_, 1);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_b_1487_);
if (v_isSharedCheck_1516_ == 0)
{
lean_object* v_unused_1517_; 
v_unused_1517_ = lean_ctor_get(v_b_1487_, 0);
lean_dec(v_unused_1517_);
v___x_1508_ = v_b_1487_;
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
else
{
lean_inc(v_snd_1506_);
lean_dec(v_b_1487_);
v___x_1508_ = lean_box(0);
v_isShared_1509_ = v_isSharedCheck_1516_;
goto v_resetjp_1507_;
}
v_resetjp_1507_:
{
lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1510_ = lean_array_uget_borrowed(v_as_1484_, v_i_1485_);
lean_inc(v___x_1510_);
v___x_1511_ = lean_array_push(v_snd_1506_, v___x_1510_);
v___x_1512_ = lean_box(v___x_1493_);
if (v_isShared_1509_ == 0)
{
lean_ctor_set(v___x_1508_, 1, v___x_1511_);
lean_ctor_set(v___x_1508_, 0, v___x_1512_);
v___x_1514_ = v___x_1508_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
lean_ctor_set(v_reuseFailAlloc_1515_, 1, v___x_1511_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
v___y_1489_ = v___x_1514_;
goto v___jp_1488_;
}
}
}
}
else
{
return v_b_1487_;
}
v___jp_1488_:
{
size_t v___x_1490_; size_t v___x_1491_; 
v___x_1490_ = ((size_t)1ULL);
v___x_1491_ = lean_usize_add(v_i_1485_, v___x_1490_);
v_i_1485_ = v___x_1491_;
v_b_1487_ = v___y_1489_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3___boxed(lean_object* v___x_1518_, lean_object* v_as_1519_, lean_object* v_i_1520_, lean_object* v_stop_1521_, lean_object* v_b_1522_){
_start:
{
uint8_t v___x_1019__boxed_1523_; size_t v_i_boxed_1524_; size_t v_stop_boxed_1525_; lean_object* v_res_1526_; 
v___x_1019__boxed_1523_ = lean_unbox(v___x_1518_);
v_i_boxed_1524_ = lean_unbox_usize(v_i_1520_);
lean_dec(v_i_1520_);
v_stop_boxed_1525_ = lean_unbox_usize(v_stop_1521_);
lean_dec(v_stop_1521_);
v_res_1526_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3(v___x_1019__boxed_1523_, v_as_1519_, v_i_boxed_1524_, v_stop_boxed_1525_, v_b_1522_);
lean_dec_ref(v_as_1519_);
return v_res_1526_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(lean_object* v_ev_1527_, size_t v_sz_1528_, size_t v_i_1529_, lean_object* v_bs_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
uint8_t v___x_1538_; 
v___x_1538_ = lean_usize_dec_lt(v_i_1529_, v_sz_1528_);
if (v___x_1538_ == 0)
{
uint8_t v_tag_1539_; 
lean_dec_ref(v_ev_1527_);
v_tag_1539_ = 0;
struct lean_results_1 _res = {v_bs_1530_, v_tag_1539_};
return _res;
}
else
{
lean_object* v_v_1540_; lean_object* v___x_1541_; lean_object* v_bs_x27_1542_; lean_object* v___x_1543_; 
v_v_1540_ = lean_array_uget(v_bs_1530_, v_i_1529_);
v___x_1541_ = lean_unsigned_to_nat(0u);
v_bs_x27_1542_ = lean_array_uset(v_bs_1530_, v_i_1529_, v___x_1541_);
lean_inc_ref(v_ev_1527_);
lean_inc(v___y_1536_);
lean_inc_ref(v___y_1535_);
lean_inc(v___y_1534_);
lean_inc_ref(v___y_1533_);
lean_inc(v___y_1532_);
lean_inc_ref(v___y_1531_);
v___x_1543_ = lean_apply_8(v_ev_1527_, v_v_1540_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, lean_box(0));
if (lean_ptr_tag(v___x_1543_) == 0)
{
lean_object* v_a_1544_; size_t v___x_1545_; size_t v___x_1546_; lean_object* v___x_1547_; 
v_a_1544_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1544_);
lean_dec_ref_known(v___x_1543_, 1);
v___x_1545_ = ((size_t)1ULL);
v___x_1546_ = lean_usize_add(v_i_1529_, v___x_1545_);
v___x_1547_ = lean_array_uset(v_bs_x27_1542_, v_i_1529_, v_a_1544_);
v_i_1529_ = v___x_1546_;
v_bs_1530_ = v___x_1547_;
goto _start;
}
else
{
lean_object* v_a_1550_; uint8_t v_tag_1551_; 
lean_dec_ref(v_bs_x27_1542_);
lean_dec_ref(v_ev_1527_);
v_a_1550_ = lean_ctor_get(v___x_1543_, 0);
lean_inc(v_a_1550_);
lean_dec_ref_known(v___x_1543_, 1);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v_a_1550_, v_tag_1551_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg___boxed(lean_object* v_ev_1552_, lean_object* v_sz_1553_, lean_object* v_i_1554_, lean_object* v_bs_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
size_t v_sz_boxed_1563_; size_t v_i_boxed_1564_; lean_object* v_res_1565_; 
v_sz_boxed_1563_ = lean_unbox_usize(v_sz_1553_);
lean_dec(v_sz_1553_);
v_i_boxed_1564_ = lean_unbox_usize(v_i_1554_);
lean_dec(v_i_1554_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(v_ev_1552_, v_sz_boxed_1563_, v_i_boxed_1564_, v_bs_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
return v_res_1565_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1571_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1572_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2));
v___x_1573_ = l_Lean_Expr_const___override(v___x_1572_, v___x_1571_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2(lean_object* v_typeExpr_1574_, lean_object* v_as_1575_, size_t v_i_1576_, size_t v_stop_1577_, lean_object* v_b_1578_){
_start:
{
uint8_t v___x_1579_; 
v___x_1579_ = lean_usize_dec_eq(v_i_1576_, v_stop_1577_);
if (v___x_1579_ == 0)
{
size_t v___x_1580_; size_t v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1580_ = ((size_t)1ULL);
v___x_1581_ = lean_usize_sub(v_i_1576_, v___x_1580_);
v___x_1582_ = lean_array_uget_borrowed(v_as_1575_, v___x_1581_);
v___x_1583_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3);
lean_inc(v___x_1582_);
lean_inc_ref(v_typeExpr_1574_);
v___x_1584_ = l_Lean_mkApp3(v___x_1583_, v_typeExpr_1574_, v___x_1582_, v_b_1578_);
v_i_1576_ = v___x_1581_;
v_b_1578_ = v___x_1584_;
goto _start;
}
else
{
lean_dec_ref(v_typeExpr_1574_);
return v_b_1578_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___boxed(lean_object* v_typeExpr_1586_, lean_object* v_as_1587_, lean_object* v_i_1588_, lean_object* v_stop_1589_, lean_object* v_b_1590_){
_start:
{
size_t v_i_boxed_1591_; size_t v_stop_boxed_1592_; lean_object* v_res_1593_; 
v_i_boxed_1591_ = lean_unbox_usize(v_i_1588_);
lean_dec(v_i_1588_);
v_stop_boxed_1592_ = lean_unbox_usize(v_stop_1589_);
lean_dec(v_stop_1589_);
v_res_1593_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2(v_typeExpr_1586_, v_as_1587_, v_i_boxed_1591_, v_stop_boxed_1592_, v_b_1590_);
lean_dec_ref(v_as_1587_);
return v_res_1593_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0(size_t v_sz_1594_, size_t v_i_1595_, lean_object* v_bs_1596_){
_start:
{
uint8_t v___x_1597_; 
v___x_1597_ = lean_usize_dec_lt(v_i_1595_, v_sz_1594_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; 
v___x_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1598_, 0, v_bs_1596_);
return v___x_1598_;
}
else
{
lean_object* v_v_1599_; lean_object* v___x_1600_; lean_object* v_bs_x27_1601_; size_t v___x_1602_; size_t v___x_1603_; lean_object* v___x_1604_; 
v_v_1599_ = lean_array_uget(v_bs_1596_, v_i_1595_);
v___x_1600_ = lean_unsigned_to_nat(0u);
v_bs_x27_1601_ = lean_array_uset(v_bs_1596_, v_i_1595_, v___x_1600_);
v___x_1602_ = ((size_t)1ULL);
v___x_1603_ = lean_usize_add(v_i_1595_, v___x_1602_);
v___x_1604_ = lean_array_uset(v_bs_x27_1601_, v_i_1595_, v_v_1599_);
v_i_1595_ = v___x_1603_;
v_bs_1596_ = v___x_1604_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0___boxed(lean_object* v_sz_1606_, lean_object* v_i_1607_, lean_object* v_bs_1608_){
_start:
{
size_t v_sz_boxed_1609_; size_t v_i_boxed_1610_; lean_object* v_res_1611_; 
v_sz_boxed_1609_ = lean_unbox_usize(v_sz_1606_);
lean_dec(v_sz_1606_);
v_i_boxed_1610_ = lean_unbox_usize(v_i_1607_);
lean_dec(v_i_1607_);
v_res_1611_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0(v_sz_boxed_1609_, v_i_boxed_1610_, v_bs_1608_);
return v_res_1611_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1(void){
_start:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1614_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1615_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__0));
v___x_1616_ = l_Lean_Expr_const___override(v___x_1615_, v___x_1614_);
return v___x_1616_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6(void){
_start:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1624_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1625_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5));
v___x_1626_ = l_Lean_Expr_const___override(v___x_1625_, v___x_1624_);
return v___x_1626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg(lean_object* v_typeExpr_1629_, lean_object* v_ev_1630_, lean_object* v_stx_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_, lean_object* v_a_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v_toCold_1639_; lean_object* v_currRecDepth_1640_; lean_object* v_ref_1641_; uint16_t v_optionFlags_1642_; uint8_t v_suppressElabErrors_1643_; uint8_t v_checkDeprecated_1644_; uint8_t v_isRecordingDeps_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v_a_1651_; lean_object* v_snd_1652_; lean_object* v___y_1665_; lean_object* v___y_1666_; lean_object* v___y_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v_toCold_1639_ = lean_ctor_get(v_a_1636_, 0);
v_currRecDepth_1640_ = lean_ctor_get(v_a_1636_, 1);
v_ref_1641_ = lean_ctor_get(v_a_1636_, 2);
v_optionFlags_1642_ = lean_ctor_get_uint16(v_a_1636_, sizeof(void*)*3);
v_suppressElabErrors_1643_ = lean_ctor_get_uint8(v_a_1636_, sizeof(void*)*3 + 2);
v_checkDeprecated_1644_ = lean_ctor_get_uint8(v_a_1636_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1645_ = lean_ctor_get_uint8(v_a_1636_, sizeof(void*)*3 + 4);
v___x_1646_ = lean_unsigned_to_nat(0u);
v___x_1647_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1);
lean_inc_ref(v_typeExpr_1629_);
v___x_1648_ = l_Lean_Expr_app___override(v___x_1647_, v_typeExpr_1629_);
v___x_1649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
lean_inc(v_stx_1631_);
v___x_1671_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_1631_);
v___x_1672_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__3));
lean_inc(v___x_1671_);
v___x_1673_ = l_Lean_Syntax_isOfKind(v___x_1671_, v___x_1672_);
if (v___x_1673_ == 0)
{
lean_object* v___x_1674_; 
lean_dec(v___x_1671_);
lean_dec_ref_known(v___x_1649_, 1);
lean_dec(v_stx_1631_);
lean_dec_ref(v_ev_1630_);
lean_dec_ref(v_typeExpr_1629_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_1674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1674_, 0, _res.v0);
}
v___y_1670_ = v___x_1674_;
goto v___jp_1669_;
}
else
{
lean_object* v_ref_1675_; lean_object* v___x_1676_; lean_object* v___y_1678_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; uint8_t v___x_1702_; 
v_ref_1675_ = l_Lean_replaceRef(v_stx_1631_, v_ref_1641_);
lean_inc(v_currRecDepth_1640_);
lean_inc_ref(v_toCold_1639_);
v___x_1676_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1676_, 0, v_toCold_1639_);
lean_ctor_set(v___x_1676_, 1, v_currRecDepth_1640_);
lean_ctor_set(v___x_1676_, 2, v_ref_1675_);
lean_ctor_set_uint16(v___x_1676_, sizeof(void*)*3, v_optionFlags_1642_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 2, v_suppressElabErrors_1643_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 3, v_checkDeprecated_1644_);
lean_ctor_set_uint8(v___x_1676_, sizeof(void*)*3 + 4, v_isRecordingDeps_1645_);
v___x_1697_ = lean_unsigned_to_nat(1u);
v___x_1698_ = l_Lean_Syntax_getArg(v___x_1671_, v___x_1697_);
lean_dec(v___x_1671_);
v___x_1699_ = l_Lean_Syntax_getArgs(v___x_1698_);
lean_dec(v___x_1698_);
v___x_1700_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__7));
v___x_1701_ = lean_array_get_size(v___x_1699_);
v___x_1702_ = lean_nat_dec_lt(v___x_1646_, v___x_1701_);
if (v___x_1702_ == 0)
{
lean_dec_ref(v___x_1699_);
v___y_1678_ = v___x_1700_;
goto v___jp_1677_;
}
else
{
lean_object* v___x_1703_; lean_object* v___x_1704_; size_t v___x_1705_; size_t v___x_1706_; lean_object* v___x_1707_; lean_object* v_snd_1708_; 
v___x_1703_ = lean_box(v___x_1702_);
v___x_1704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1704_, 0, v___x_1703_);
lean_ctor_set(v___x_1704_, 1, v___x_1700_);
v___x_1705_ = ((size_t)0ULL);
v___x_1706_ = lean_usize_of_nat(v___x_1701_);
v___x_1707_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3(v___x_1673_, v___x_1699_, v___x_1705_, v___x_1706_, v___x_1704_);
lean_dec_ref(v___x_1699_);
v_snd_1708_ = lean_ctor_get(v___x_1707_, 1);
lean_inc(v_snd_1708_);
lean_dec_ref(v___x_1707_);
v___y_1678_ = v_snd_1708_;
goto v___jp_1677_;
}
v___jp_1677_:
{
size_t v_sz_1679_; size_t v___x_1680_; lean_object* v___x_1681_; 
v_sz_1679_ = lean_array_size(v___y_1678_);
v___x_1680_ = ((size_t)0ULL);
v___x_1681_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0(v_sz_1679_, v___x_1680_, v___y_1678_);
if (!lean_is_scalar(v___x_1681_))
{
lean_object* v_val_1683_; size_t v_sz_1684_; lean_object* v___y_1685_; uint8_t v___y_1686_; 
v_val_1683_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_val_1683_);
lean_dec_ref_known(v___x_1681_, 1);
v_sz_1684_ = lean_array_size(v_val_1683_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(v_ev_1630_, v_sz_1684_, v___x_1680_, v_val_1683_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v___x_1676_, v_a_1637_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
lean_dec_ref_known(v___x_1676_, 3);
if (v___y_1686_ == 0)
{
lean_object* v___x_1687_; lean_object* v_fst_1688_; lean_object* v_snd_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v___x_1693_; 
v___x_1687_ = l_Array_unzip___redArg(v___y_1685_);
lean_dec(v___y_1685_);
v_fst_1688_ = lean_ctor_get(v___x_1687_, 0);
lean_inc(v_fst_1688_);
v_snd_1689_ = lean_ctor_get(v___x_1687_, 1);
lean_inc(v_snd_1689_);
lean_dec_ref(v___x_1687_);
v___x_1690_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6, &l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6);
lean_inc_ref(v_typeExpr_1629_);
v___x_1691_ = l_Lean_Expr_app___override(v___x_1690_, v_typeExpr_1629_);
v___x_1692_ = lean_array_get_size(v_snd_1689_);
v___x_1693_ = lean_nat_dec_lt(v___x_1646_, v___x_1692_);
if (v___x_1693_ == 0)
{
lean_dec(v_snd_1689_);
lean_dec_ref(v_typeExpr_1629_);
v___y_1665_ = v_fst_1688_;
v___y_1666_ = v___x_1691_;
goto v___jp_1664_;
}
else
{
size_t v___x_1694_; lean_object* v___x_1695_; 
v___x_1694_ = lean_usize_of_nat(v___x_1692_);
v___x_1695_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2(v_typeExpr_1629_, v_snd_1689_, v___x_1694_, v___x_1680_, v___x_1691_);
lean_dec(v_snd_1689_);
v___y_1665_ = v_fst_1688_;
v___y_1666_ = v___x_1695_;
goto v___jp_1664_;
}
}
else
{
uint8_t v_tag_1696_; 
lean_dec_ref_known(v___x_1649_, 1);
lean_dec(v_stx_1631_);
lean_dec_ref(v_typeExpr_1629_);
v_tag_1696_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1696_};
return _res;
}
}
else
{
lean_object* v___x_1682_; 
lean_dec_ref_known(v___x_1676_, 3);
lean_dec_ref_known(v___x_1649_, 1);
lean_dec(v_stx_1631_);
lean_dec_ref(v_ev_1630_);
lean_dec_ref(v_typeExpr_1629_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1682_, 0, _res.v0);
}
v___y_1670_ = v___x_1682_;
goto v___jp_1669_;
}
}
}
v___jp_1650_:
{
lean_object* v___x_1653_; lean_object* v_infoState_1654_; uint8_t v_enabled_1655_; 
v___x_1653_ = lean_st_ref_get(v_a_1637_);
v_infoState_1654_ = lean_ctor_get(v___x_1653_, 8);
lean_inc_ref(v_infoState_1654_);
lean_dec(v___x_1653_);
v_enabled_1655_ = lean_ctor_get_uint8(v_infoState_1654_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1654_);
if (v_enabled_1655_ == 0)
{
uint8_t v_tag_1656_; 
lean_dec_ref(v_snd_1652_);
lean_dec_ref_known(v___x_1649_, 1);
lean_dec(v_stx_1631_);
v_tag_1656_ = 0;
struct lean_results_1 _res = {v_a_1651_, v_tag_1656_};
return _res;
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v___x_1659_; lean_object* v___y_1660_; uint8_t v___y_1661_; 
v___x_1657_ = lean_box(0);
v___x_1658_ = lean_box(0);
v___x_1659_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_1631_, v_snd_1652_, v___x_1649_, v___x_1657_, v___x_1658_, v___x_1659_, v___x_1659_, v_a_1632_, v_a_1633_, v_a_1634_, v_a_1635_, v_a_1636_, v_a_1637_);
v___y_1660_ = _res.v0;
v___y_1661_ = _res.v1;
}
if (v___y_1661_ == 0)
{
uint8_t v_tag_1662_; 
lean_dec(v___y_1660_);
v_tag_1662_ = 0;
struct lean_results_1 _res = {v_a_1651_, v_tag_1662_};
return _res;
}
else
{
uint8_t v_tag_1663_; 
lean_dec_ref(v_a_1651_);
v_tag_1663_ = 1;
struct lean_results_1 _res = {v___y_1660_, v_tag_1663_};
return _res;
}
}
}
v___jp_1664_:
{
lean_object* v___x_1667_; lean_object* v___x_1668_; 
v___x_1667_ = lean_array_to_list(v___y_1665_);
lean_inc_ref(v___y_1666_);
v___x_1668_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1667_);
lean_ctor_set(v___x_1668_, 1, v___y_1666_);
v_a_1651_ = v___x_1668_;
v_snd_1652_ = v___y_1666_;
goto v___jp_1650_;
}
v___jp_1669_:
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1670_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1670_);
lean_dec_ref(v___y_1670_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___boxed(lean_object* v_typeExpr_1709_, lean_object* v_ev_1710_, lean_object* v_stx_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_){
_start:
{
lean_object* v_res_1719_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg(v_typeExpr_1709_, v_ev_1710_, v_stx_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_);
v_res_1719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1719_, 0, _res.v0);
}
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
lean_dec(v_a_1715_);
lean_dec_ref(v_a_1714_);
lean_dec(v_a_1713_);
lean_dec_ref(v_a_1712_);
return v_res_1719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalListStx(lean_object* v_00_u03b1_1720_, lean_object* v_typeExpr_1721_, lean_object* v_ev_1722_, lean_object* v_stx_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg(v_typeExpr_1721_, v_ev_1722_, v_stx_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___boxed(lean_object* v_00_u03b1_1733_, lean_object* v_typeExpr_1734_, lean_object* v_ev_1735_, lean_object* v_stx_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalListStx(v_00_u03b1_1733_, v_typeExpr_1734_, v_ev_1735_, v_stx_1736_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
lean_dec(v_a_1740_);
lean_dec_ref(v_a_1739_);
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1(lean_object* v_00_u03b1_1745_, lean_object* v_ev_1746_, size_t v_sz_1747_, size_t v_i_1748_, lean_object* v_bs_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(v_ev_1746_, v_sz_1747_, v_i_1748_, v_bs_1749_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___boxed(lean_object* v_00_u03b1_1759_, lean_object* v_ev_1760_, lean_object* v_sz_1761_, lean_object* v_i_1762_, lean_object* v_bs_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_){
_start:
{
size_t v_sz_boxed_1771_; size_t v_i_boxed_1772_; lean_object* v_res_1773_; 
v_sz_boxed_1771_ = lean_unbox_usize(v_sz_1761_);
lean_dec(v_sz_1761_);
v_i_boxed_1772_ = lean_unbox_usize(v_i_1762_);
lean_dec(v_i_1762_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1(v_00_u03b1_1759_, v_ev_1760_, v_sz_boxed_1771_, v_i_boxed_1772_, v_bs_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec(v___y_1767_);
lean_dec_ref(v___y_1766_);
lean_dec(v___y_1765_);
lean_dec_ref(v___y_1764_);
return v_res_1773_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0(lean_object* v_typeExpr_1774_, lean_object* v_as_1775_, size_t v_i_1776_, size_t v_stop_1777_, lean_object* v_b_1778_){
_start:
{
uint8_t v___x_1779_; 
v___x_1779_ = lean_usize_dec_eq(v_i_1776_, v_stop_1777_);
if (v___x_1779_ == 0)
{
size_t v___x_1780_; size_t v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1780_ = ((size_t)1ULL);
v___x_1781_ = lean_usize_sub(v_i_1776_, v___x_1780_);
v___x_1782_ = lean_array_uget_borrowed(v_as_1775_, v___x_1781_);
v___x_1783_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__3);
lean_inc(v___x_1782_);
lean_inc_ref(v_typeExpr_1774_);
v___x_1784_ = l_Lean_mkApp3(v___x_1783_, v_typeExpr_1774_, v___x_1782_, v_b_1778_);
v_i_1776_ = v___x_1781_;
v_b_1778_ = v___x_1784_;
goto _start;
}
else
{
lean_dec_ref(v_typeExpr_1774_);
return v_b_1778_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0___boxed(lean_object* v_typeExpr_1786_, lean_object* v_as_1787_, lean_object* v_i_1788_, lean_object* v_stop_1789_, lean_object* v_b_1790_){
_start:
{
size_t v_i_boxed_1791_; size_t v_stop_boxed_1792_; lean_object* v_res_1793_; 
v_i_boxed_1791_ = lean_unbox_usize(v_i_1788_);
lean_dec(v_i_1788_);
v_stop_boxed_1792_ = lean_unbox_usize(v_stop_1789_);
lean_dec(v_stop_1789_);
v_res_1793_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0(v_typeExpr_1786_, v_as_1787_, v_i_boxed_1791_, v_stop_boxed_1792_, v_b_1790_);
lean_dec_ref(v_as_1787_);
return v_res_1793_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2(void){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
v___x_1797_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1798_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__1));
v___x_1799_ = l_Lean_Expr_const___override(v___x_1798_, v___x_1797_);
return v___x_1799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg(lean_object* v_typeExpr_1804_, lean_object* v_ev_1805_, lean_object* v_stx_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_){
_start:
{
lean_object* v_toCold_1814_; lean_object* v_currRecDepth_1815_; lean_object* v_ref_1816_; uint16_t v_optionFlags_1817_; uint8_t v_suppressElabErrors_1818_; uint8_t v_checkDeprecated_1819_; uint8_t v_isRecordingDeps_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v_a_1827_; lean_object* v_snd_1828_; lean_object* v___y_1841_; lean_object* v___y_1842_; lean_object* v___y_1843_; lean_object* v___y_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
v_toCold_1814_ = lean_ctor_get(v_a_1811_, 0);
v_currRecDepth_1815_ = lean_ctor_get(v_a_1811_, 1);
v_ref_1816_ = lean_ctor_get(v_a_1811_, 2);
v_optionFlags_1817_ = lean_ctor_get_uint16(v_a_1811_, sizeof(void*)*3);
v_suppressElabErrors_1818_ = lean_ctor_get_uint8(v_a_1811_, sizeof(void*)*3 + 2);
v_checkDeprecated_1819_ = lean_ctor_get_uint8(v_a_1811_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1820_ = lean_ctor_get_uint8(v_a_1811_, sizeof(void*)*3 + 4);
v___x_1821_ = lean_unsigned_to_nat(0u);
v___x_1822_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1823_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2);
lean_inc_ref(v_typeExpr_1804_);
v___x_1824_ = l_Lean_Expr_app___override(v___x_1823_, v_typeExpr_1804_);
v___x_1825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1825_, 0, v___x_1824_);
lean_inc(v_stx_1806_);
v___x_1851_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_1806_);
v___x_1852_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__5));
lean_inc(v___x_1851_);
v___x_1853_ = l_Lean_Syntax_isOfKind(v___x_1851_, v___x_1852_);
if (v___x_1853_ == 0)
{
lean_object* v___x_1854_; 
lean_dec(v___x_1851_);
lean_dec_ref_known(v___x_1825_, 1);
lean_dec(v_stx_1806_);
lean_dec_ref(v_ev_1805_);
lean_dec_ref(v_typeExpr_1804_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_1854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1854_, 0, _res.v0);
}
v___y_1850_ = v___x_1854_;
goto v___jp_1849_;
}
else
{
lean_object* v_ref_1855_; lean_object* v___x_1856_; lean_object* v___y_1858_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; uint8_t v___x_1883_; 
v_ref_1855_ = l_Lean_replaceRef(v_stx_1806_, v_ref_1816_);
lean_inc(v_currRecDepth_1815_);
lean_inc_ref(v_toCold_1814_);
v___x_1856_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1856_, 0, v_toCold_1814_);
lean_ctor_set(v___x_1856_, 1, v_currRecDepth_1815_);
lean_ctor_set(v___x_1856_, 2, v_ref_1855_);
lean_ctor_set_uint16(v___x_1856_, sizeof(void*)*3, v_optionFlags_1817_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*3 + 2, v_suppressElabErrors_1818_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*3 + 3, v_checkDeprecated_1819_);
lean_ctor_set_uint8(v___x_1856_, sizeof(void*)*3 + 4, v_isRecordingDeps_1820_);
v___x_1878_ = lean_unsigned_to_nat(1u);
v___x_1879_ = l_Lean_Syntax_getArg(v___x_1851_, v___x_1878_);
lean_dec(v___x_1851_);
v___x_1880_ = l_Lean_Syntax_getArgs(v___x_1879_);
lean_dec(v___x_1879_);
v___x_1881_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__7));
v___x_1882_ = lean_array_get_size(v___x_1880_);
v___x_1883_ = lean_nat_dec_lt(v___x_1821_, v___x_1882_);
if (v___x_1883_ == 0)
{
lean_dec_ref(v___x_1880_);
v___y_1858_ = v___x_1881_;
goto v___jp_1857_;
}
else
{
lean_object* v___x_1884_; lean_object* v___x_1885_; size_t v___x_1886_; size_t v___x_1887_; lean_object* v___x_1888_; lean_object* v_snd_1889_; 
v___x_1884_ = lean_box(v___x_1883_);
v___x_1885_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1885_, 0, v___x_1884_);
lean_ctor_set(v___x_1885_, 1, v___x_1881_);
v___x_1886_ = ((size_t)0ULL);
v___x_1887_ = lean_usize_of_nat(v___x_1882_);
v___x_1888_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__3(v___x_1853_, v___x_1880_, v___x_1886_, v___x_1887_, v___x_1885_);
lean_dec_ref(v___x_1880_);
v_snd_1889_ = lean_ctor_get(v___x_1888_, 1);
lean_inc(v_snd_1889_);
lean_dec_ref(v___x_1888_);
v___y_1858_ = v_snd_1889_;
goto v___jp_1857_;
}
v___jp_1857_:
{
size_t v_sz_1859_; size_t v___x_1860_; lean_object* v___x_1861_; 
v_sz_1859_ = lean_array_size(v___y_1858_);
v___x_1860_ = ((size_t)0ULL);
v___x_1861_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__0(v_sz_1859_, v___x_1860_, v___y_1858_);
if (!lean_is_scalar(v___x_1861_))
{
lean_object* v_val_1863_; size_t v_sz_1864_; lean_object* v___y_1865_; uint8_t v___y_1866_; 
v_val_1863_ = lean_ctor_get(v___x_1861_, 0);
lean_inc(v_val_1863_);
lean_dec_ref_known(v___x_1861_, 1);
v_sz_1864_ = lean_array_size(v_val_1863_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__1___redArg(v_ev_1805_, v_sz_1864_, v___x_1860_, v_val_1863_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v___x_1856_, v_a_1812_);
v___y_1865_ = _res.v0;
v___y_1866_ = _res.v1;
}
lean_dec_ref_known(v___x_1856_, 3);
if (v___y_1866_ == 0)
{
lean_object* v___x_1867_; lean_object* v_fst_1868_; lean_object* v_snd_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; uint8_t v___x_1874_; 
v___x_1867_ = l_Array_unzip___redArg(v___y_1865_);
lean_dec(v___y_1865_);
v_fst_1868_ = lean_ctor_get(v___x_1867_, 0);
lean_inc(v_fst_1868_);
v_snd_1869_ = lean_ctor_get(v___x_1867_, 1);
lean_inc(v_snd_1869_);
lean_dec_ref(v___x_1867_);
v___x_1870_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__0));
v___x_1871_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6, &l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__6);
lean_inc_ref(v_typeExpr_1804_);
v___x_1872_ = l_Lean_Expr_app___override(v___x_1871_, v_typeExpr_1804_);
v___x_1873_ = lean_array_get_size(v_snd_1869_);
v___x_1874_ = lean_nat_dec_lt(v___x_1821_, v___x_1873_);
if (v___x_1874_ == 0)
{
lean_dec(v_snd_1869_);
v___y_1841_ = v___x_1870_;
v___y_1842_ = v_fst_1868_;
v___y_1843_ = v___x_1872_;
goto v___jp_1840_;
}
else
{
size_t v___x_1875_; lean_object* v___x_1876_; 
v___x_1875_ = lean_usize_of_nat(v___x_1873_);
lean_inc_ref(v_typeExpr_1804_);
v___x_1876_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalArrayStx_spec__0(v_typeExpr_1804_, v_snd_1869_, v___x_1875_, v___x_1860_, v___x_1872_);
lean_dec(v_snd_1869_);
v___y_1841_ = v___x_1870_;
v___y_1842_ = v_fst_1868_;
v___y_1843_ = v___x_1876_;
goto v___jp_1840_;
}
}
else
{
uint8_t v_tag_1877_; 
lean_dec_ref_known(v___x_1825_, 1);
lean_dec(v_stx_1806_);
lean_dec_ref(v_typeExpr_1804_);
v_tag_1877_ = 1;
struct lean_results_1 _res = {v___y_1865_, v_tag_1877_};
return _res;
}
}
else
{
lean_object* v___x_1862_; 
lean_dec_ref_known(v___x_1856_, 3);
lean_dec_ref_known(v___x_1825_, 1);
lean_dec(v_stx_1806_);
lean_dec_ref(v_ev_1805_);
lean_dec_ref(v_typeExpr_1804_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_1862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1862_, 0, _res.v0);
}
v___y_1850_ = v___x_1862_;
goto v___jp_1849_;
}
}
}
v___jp_1826_:
{
lean_object* v___x_1829_; lean_object* v_infoState_1830_; uint8_t v_enabled_1831_; 
v___x_1829_ = lean_st_ref_get(v_a_1812_);
v_infoState_1830_ = lean_ctor_get(v___x_1829_, 8);
lean_inc_ref(v_infoState_1830_);
lean_dec(v___x_1829_);
v_enabled_1831_ = lean_ctor_get_uint8(v_infoState_1830_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1830_);
if (v_enabled_1831_ == 0)
{
uint8_t v_tag_1832_; 
lean_dec_ref(v_snd_1828_);
lean_dec_ref_known(v___x_1825_, 1);
lean_dec(v_stx_1806_);
v_tag_1832_ = 0;
struct lean_results_1 _res = {v_a_1827_, v_tag_1832_};
return _res;
}
else
{
lean_object* v___x_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; lean_object* v___y_1836_; uint8_t v___y_1837_; 
v___x_1833_ = lean_box(0);
v___x_1834_ = lean_box(0);
v___x_1835_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_1806_, v_snd_1828_, v___x_1825_, v___x_1833_, v___x_1834_, v___x_1835_, v___x_1835_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_);
v___y_1836_ = _res.v0;
v___y_1837_ = _res.v1;
}
if (v___y_1837_ == 0)
{
uint8_t v_tag_1838_; 
lean_dec(v___y_1836_);
v_tag_1838_ = 0;
struct lean_results_1 _res = {v_a_1827_, v_tag_1838_};
return _res;
}
else
{
uint8_t v_tag_1839_; 
lean_dec_ref(v_a_1827_);
v_tag_1839_ = 1;
struct lean_results_1 _res = {v___y_1836_, v_tag_1839_};
return _res;
}
}
}
v___jp_1840_:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1844_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__3));
lean_inc_ref(v___y_1841_);
v___x_1845_ = l_Lean_Name_mkStr2(v___y_1841_, v___x_1844_);
v___x_1846_ = l_Lean_Expr_const___override(v___x_1845_, v___x_1822_);
v___x_1847_ = l_Lean_mkAppB(v___x_1846_, v_typeExpr_1804_, v___y_1843_);
lean_inc_ref(v___x_1847_);
v___x_1848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1848_, 0, v___y_1842_);
lean_ctor_set(v___x_1848_, 1, v___x_1847_);
v_a_1827_ = v___x_1848_;
v_snd_1828_ = v___x_1847_;
goto v___jp_1826_;
}
v___jp_1849_:
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1850_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1850_);
lean_dec_ref(v___y_1850_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___boxed(lean_object* v_typeExpr_1890_, lean_object* v_ev_1891_, lean_object* v_stx_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_){
_start:
{
lean_object* v_res_1900_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg(v_typeExpr_1890_, v_ev_1891_, v_stx_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_, v_a_1897_, v_a_1898_);
v_res_1900_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1900_, 0, _res.v0);
}
lean_dec(v_a_1898_);
lean_dec_ref(v_a_1897_);
lean_dec(v_a_1896_);
lean_dec_ref(v_a_1895_);
lean_dec(v_a_1894_);
lean_dec_ref(v_a_1893_);
return v_res_1900_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx(lean_object* v_00_u03b1_1901_, lean_object* v_typeExpr_1902_, lean_object* v_ev_1903_, lean_object* v_stx_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg(v_typeExpr_1902_, v_ev_1903_, v_stx_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___boxed(lean_object* v_00_u03b1_1914_, lean_object* v_typeExpr_1915_, lean_object* v_ev_1916_, lean_object* v_stx_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx(v_00_u03b1_1914_, v_typeExpr_1915_, v_ev_1916_, v_stx_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v_a_1923_);
lean_dec_ref(v_a_1922_);
lean_dec(v_a_1921_);
lean_dec_ref(v_a_1920_);
lean_dec(v_a_1919_);
lean_dec_ref(v_a_1918_);
return v_res_1925_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2(void){
_start:
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; 
v___x_1929_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__9);
v___x_1930_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__8);
v___x_1931_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
lean_ctor_set(v___x_1931_, 1, v___x_1929_);
return v___x_1931_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3(void){
_start:
{
lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; 
v___x_1932_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2);
v___x_1933_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__1));
v___x_1934_ = l_Lean_Expr_const___override(v___x_1933_, v___x_1932_);
return v___x_1934_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12(void){
_start:
{
lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1954_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__2);
v___x_1955_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__11));
v___x_1956_ = l_Lean_Expr_const___override(v___x_1955_, v___x_1954_);
return v___x_1956_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg(lean_object* v_typeExpr_1957_, lean_object* v_typeExpr_x27_1958_, lean_object* v_ev_1959_, lean_object* v_ev_x27_1960_, lean_object* v_stx_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_toCold_1969_; lean_object* v_currRecDepth_1970_; lean_object* v_ref_1971_; uint16_t v_optionFlags_1972_; uint8_t v_suppressElabErrors_1973_; uint8_t v_checkDeprecated_1974_; uint8_t v_isRecordingDeps_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v_a_1981_; lean_object* v_snd_1982_; lean_object* v___y_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; uint8_t v___x_1998_; 
v_toCold_1969_ = lean_ctor_get(v_a_1966_, 0);
v_currRecDepth_1970_ = lean_ctor_get(v_a_1966_, 1);
v_ref_1971_ = lean_ctor_get(v_a_1966_, 2);
v_optionFlags_1972_ = lean_ctor_get_uint16(v_a_1966_, sizeof(void*)*3);
v_suppressElabErrors_1973_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 2);
v_checkDeprecated_1974_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1975_ = lean_ctor_get_uint8(v_a_1966_, sizeof(void*)*3 + 4);
v___x_1976_ = lean_unsigned_to_nat(0u);
v___x_1977_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3);
lean_inc_ref(v_typeExpr_x27_1958_);
lean_inc_ref(v_typeExpr_1957_);
v___x_1978_ = l_Lean_mkAppB(v___x_1977_, v_typeExpr_1957_, v_typeExpr_x27_1958_);
v___x_1979_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1979_, 0, v___x_1978_);
lean_inc(v_stx_1961_);
v___x_1996_ = l___private_Lean_Elab_ConfigEval_Basic_0__Lean_Elab_ConfigEval_stripParens(v_stx_1961_);
v___x_1997_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__5));
lean_inc(v___x_1996_);
v___x_1998_ = l_Lean_Syntax_isOfKind(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
lean_object* v___x_1999_; 
lean_dec(v___x_1996_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_1999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1999_, 0, _res.v0);
}
v___y_1995_ = v___x_1999_;
goto v___jp_1994_;
}
else
{
lean_object* v___x_2000_; lean_object* v___x_2001_; uint8_t v___x_2002_; 
v___x_2000_ = l_Lean_Syntax_getArg(v___x_1996_, v___x_1976_);
v___x_2001_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__7));
lean_inc(v___x_2000_);
v___x_2002_ = l_Lean_Syntax_isOfKind(v___x_2000_, v___x_2001_);
if (v___x_2002_ == 0)
{
lean_object* v___x_2003_; 
lean_dec(v___x_2000_);
lean_dec(v___x_1996_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_2003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2003_, 0, _res.v0);
}
v___y_1995_ = v___x_2003_;
goto v___jp_1994_;
}
else
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; uint8_t v___x_2007_; 
v___x_2004_ = lean_unsigned_to_nat(1u);
v___x_2005_ = l_Lean_Syntax_getArg(v___x_2000_, v___x_2004_);
lean_dec(v___x_2000_);
v___x_2006_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__9));
lean_inc(v___x_2005_);
v___x_2007_ = l_Lean_Syntax_isOfKind(v___x_2005_, v___x_2006_);
if (v___x_2007_ == 0)
{
lean_object* v___x_2008_; 
lean_dec(v___x_2005_);
lean_dec(v___x_1996_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_2008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2008_, 0, _res.v0);
}
v___y_1995_ = v___x_2008_;
goto v___jp_1994_;
}
else
{
lean_object* v___x_2009_; lean_object* v___x_2010_; uint8_t v___x_2011_; 
v___x_2009_ = l_Lean_Syntax_getArg(v___x_2005_, v___x_1976_);
lean_dec(v___x_2005_);
v___x_2010_ = lean_box(0);
v___x_2011_ = l_Lean_Syntax_matchesIdent(v___x_2009_, v___x_2010_);
lean_dec(v___x_2009_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; 
lean_dec(v___x_1996_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_2012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2012_, 0, _res.v0);
}
v___y_1995_ = v___x_2012_;
goto v___jp_1994_;
}
else
{
lean_object* v___x_2013_; lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_2013_ = l_Lean_Syntax_getArg(v___x_1996_, v___x_2004_);
lean_dec(v___x_1996_);
v___x_2014_ = lean_unsigned_to_nat(3u);
lean_inc(v___x_2013_);
v___x_2015_ = l_Lean_Syntax_matchesNull(v___x_2013_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; 
lean_dec(v___x_2013_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_2016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2016_, 0, _res.v0);
}
v___y_1995_ = v___x_2016_;
goto v___jp_1994_;
}
else
{
lean_object* v___x_2017_; lean_object* v___x_2018_; uint8_t v___x_2019_; 
v___x_2017_ = lean_unsigned_to_nat(2u);
v___x_2018_ = l_Lean_Syntax_getArg(v___x_2013_, v___x_2017_);
lean_inc(v___x_2018_);
v___x_2019_ = l_Lean_Syntax_matchesNull(v___x_2018_, v___x_2004_);
if (v___x_2019_ == 0)
{
lean_object* v___x_2020_; 
lean_dec(v___x_2018_);
lean_dec(v___x_2013_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_ev_1959_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
v___x_2020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2020_, 0, _res.v0);
}
v___y_1995_ = v___x_2020_;
goto v___jp_1994_;
}
else
{
lean_object* v_ref_2021_; lean_object* v___x_2022_; lean_object* v_x_2023_; lean_object* v_x_x27_2024_; lean_object* v___x_2025_; 
v_ref_2021_ = l_Lean_replaceRef(v_stx_1961_, v_ref_1971_);
lean_inc(v_currRecDepth_1970_);
lean_inc_ref(v_toCold_1969_);
v___x_2022_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2022_, 0, v_toCold_1969_);
lean_ctor_set(v___x_2022_, 1, v_currRecDepth_1970_);
lean_ctor_set(v___x_2022_, 2, v_ref_2021_);
lean_ctor_set_uint16(v___x_2022_, sizeof(void*)*3, v_optionFlags_1972_);
lean_ctor_set_uint8(v___x_2022_, sizeof(void*)*3 + 2, v_suppressElabErrors_1973_);
lean_ctor_set_uint8(v___x_2022_, sizeof(void*)*3 + 3, v_checkDeprecated_1974_);
lean_ctor_set_uint8(v___x_2022_, sizeof(void*)*3 + 4, v_isRecordingDeps_1975_);
v_x_2023_ = l_Lean_Syntax_getArg(v___x_2013_, v___x_1976_);
lean_dec(v___x_2013_);
v_x_x27_2024_ = l_Lean_Syntax_getArg(v___x_2018_, v___x_1976_);
lean_dec(v___x_2018_);
lean_inc(v_a_1967_);
lean_inc_ref(v___x_2022_);
lean_inc(v_a_1965_);
lean_inc_ref(v_a_1964_);
lean_inc(v_a_1963_);
lean_inc_ref(v_a_1962_);
v___x_2025_ = lean_apply_8(v_ev_1959_, v_x_2023_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_2022_, v_a_1967_, lean_box(0));
if (lean_ptr_tag(v___x_2025_) == 0)
{
lean_object* v_a_2026_; lean_object* v_fst_2027_; lean_object* v_snd_2028_; lean_object* v___x_2030_; uint8_t v_isShared_2031_; uint8_t v_isSharedCheck_2050_; 
v_a_2026_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_a_2026_);
lean_dec_ref_known(v___x_2025_, 1);
v_fst_2027_ = lean_ctor_get(v_a_2026_, 0);
v_snd_2028_ = lean_ctor_get(v_a_2026_, 1);
v_isSharedCheck_2050_ = !lean_is_exclusive(v_a_2026_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2030_ = v_a_2026_;
v_isShared_2031_ = v_isSharedCheck_2050_;
goto v_resetjp_2029_;
}
else
{
lean_inc(v_snd_2028_);
lean_inc(v_fst_2027_);
lean_dec(v_a_2026_);
v___x_2030_ = lean_box(0);
v_isShared_2031_ = v_isSharedCheck_2050_;
goto v_resetjp_2029_;
}
v_resetjp_2029_:
{
lean_object* v___x_2032_; 
lean_inc(v_a_1967_);
lean_inc(v_a_1965_);
lean_inc_ref(v_a_1964_);
lean_inc(v_a_1963_);
lean_inc_ref(v_a_1962_);
v___x_2032_ = lean_apply_8(v_ev_x27_1960_, v_x_x27_2024_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v___x_2022_, v_a_1967_, lean_box(0));
if (lean_ptr_tag(v___x_2032_) == 0)
{
lean_object* v_a_2033_; lean_object* v_fst_2034_; lean_object* v_snd_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2047_; 
v_a_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2033_);
lean_dec_ref_known(v___x_2032_, 1);
v_fst_2034_ = lean_ctor_get(v_a_2033_, 0);
v_snd_2035_ = lean_ctor_get(v_a_2033_, 1);
v_isSharedCheck_2047_ = !lean_is_exclusive(v_a_2033_);
if (v_isSharedCheck_2047_ == 0)
{
v___x_2037_ = v_a_2033_;
v_isShared_2038_ = v_isSharedCheck_2047_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_snd_2035_);
lean_inc(v_fst_2034_);
lean_dec(v_a_2033_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2047_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2040_; 
if (v_isShared_2038_ == 0)
{
lean_ctor_set(v___x_2037_, 1, v_fst_2034_);
lean_ctor_set(v___x_2037_, 0, v_fst_2027_);
v___x_2040_ = v___x_2037_;
goto v_reusejp_2039_;
}
else
{
lean_object* v_reuseFailAlloc_2046_; 
v_reuseFailAlloc_2046_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2046_, 0, v_fst_2027_);
lean_ctor_set(v_reuseFailAlloc_2046_, 1, v_fst_2034_);
v___x_2040_ = v_reuseFailAlloc_2046_;
goto v_reusejp_2039_;
}
v_reusejp_2039_:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2044_; 
v___x_2041_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12, &l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__12);
v___x_2042_ = l_Lean_mkApp4(v___x_2041_, v_typeExpr_1957_, v_typeExpr_x27_1958_, v_snd_2028_, v_snd_2035_);
lean_inc_ref(v___x_2042_);
if (v_isShared_2031_ == 0)
{
lean_ctor_set(v___x_2030_, 1, v___x_2042_);
lean_ctor_set(v___x_2030_, 0, v___x_2040_);
v___x_2044_ = v___x_2030_;
goto v_reusejp_2043_;
}
else
{
lean_object* v_reuseFailAlloc_2045_; 
v_reuseFailAlloc_2045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2045_, 0, v___x_2040_);
lean_ctor_set(v_reuseFailAlloc_2045_, 1, v___x_2042_);
v___x_2044_ = v_reuseFailAlloc_2045_;
goto v_reusejp_2043_;
}
v_reusejp_2043_:
{
v_a_1981_ = v___x_2044_;
v_snd_1982_ = v___x_2042_;
goto v___jp_1980_;
}
}
}
}
else
{
lean_object* v_a_2048_; uint8_t v_tag_2049_; 
lean_del_object(v___x_2030_);
lean_dec(v_snd_2028_);
lean_dec(v_fst_2027_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
v_a_2048_ = lean_ctor_get(v___x_2032_, 0);
lean_inc(v_a_2048_);
lean_dec_ref_known(v___x_2032_, 1);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v_a_2048_, v_tag_2049_};
return _res;
}
}
}
else
{
lean_object* v_a_2051_; uint8_t v_tag_2052_; 
lean_dec(v_x_x27_2024_);
lean_dec_ref_known(v___x_2022_, 3);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
lean_dec_ref(v_ev_x27_1960_);
lean_dec_ref(v_typeExpr_x27_1958_);
lean_dec_ref(v_typeExpr_1957_);
v_a_2051_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_a_2051_);
lean_dec_ref_known(v___x_2025_, 1);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v_a_2051_, v_tag_2052_};
return _res;
}
}
}
}
}
}
}
v___jp_1980_:
{
lean_object* v___x_1983_; lean_object* v_infoState_1984_; uint8_t v_enabled_1985_; 
v___x_1983_ = lean_st_ref_get(v_a_1967_);
v_infoState_1984_ = lean_ctor_get(v___x_1983_, 8);
lean_inc_ref(v_infoState_1984_);
lean_dec(v___x_1983_);
v_enabled_1985_ = lean_ctor_get_uint8(v_infoState_1984_, sizeof(void*)*3);
lean_dec_ref(v_infoState_1984_);
if (v_enabled_1985_ == 0)
{
uint8_t v_tag_1986_; 
lean_dec_ref(v_snd_1982_);
lean_dec_ref_known(v___x_1979_, 1);
lean_dec(v_stx_1961_);
v_tag_1986_ = 0;
struct lean_results_1 _res = {v_a_1981_, v_tag_1986_};
return _res;
}
else
{
lean_object* v___x_1987_; lean_object* v___x_1988_; uint8_t v___x_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1987_ = lean_box(0);
v___x_1988_ = lean_box(0);
v___x_1989_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_addTermInfo_x27(v_stx_1961_, v_snd_1982_, v___x_1979_, v___x_1987_, v___x_1988_, v___x_1989_, v___x_1989_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
uint8_t v_tag_1992_; 
lean_dec(v___y_1990_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v_a_1981_, v_tag_1992_};
return _res;
}
else
{
uint8_t v_tag_1993_; 
lean_dec_ref(v_a_1981_);
v_tag_1993_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_1993_};
return _res;
}
}
}
v___jp_1994_:
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1995_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1995_);
lean_dec_ref(v___y_1995_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___boxed(lean_object* v_typeExpr_2053_, lean_object* v_typeExpr_x27_2054_, lean_object* v_ev_2055_, lean_object* v_ev_x27_2056_, lean_object* v_stx_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_){
_start:
{
lean_object* v_res_2065_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg(v_typeExpr_2053_, v_typeExpr_x27_2054_, v_ev_2055_, v_ev_x27_2056_, v_stx_2057_, v_a_2058_, v_a_2059_, v_a_2060_, v_a_2061_, v_a_2062_, v_a_2063_);
v_res_2065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2065_, 0, _res.v0);
}
lean_dec(v_a_2063_);
lean_dec_ref(v_a_2062_);
lean_dec(v_a_2061_);
lean_dec_ref(v_a_2060_);
lean_dec(v_a_2059_);
lean_dec_ref(v_a_2058_);
return v_res_2065_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx(lean_object* v_00_u03b1_2066_, lean_object* v_00_u03b1_x27_2067_, lean_object* v_typeExpr_2068_, lean_object* v_typeExpr_x27_2069_, lean_object* v_ev_2070_, lean_object* v_ev_x27_2071_, lean_object* v_stx_2072_, lean_object* v_a_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg(v_typeExpr_2068_, v_typeExpr_x27_2069_, v_ev_2070_, v_ev_x27_2071_, v_stx_2072_, v_a_2073_, v_a_2074_, v_a_2075_, v_a_2076_, v_a_2077_, v_a_2078_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___boxed(lean_object* v_00_u03b1_2082_, lean_object* v_00_u03b1_x27_2083_, lean_object* v_typeExpr_2084_, lean_object* v_typeExpr_x27_2085_, lean_object* v_ev_2086_, lean_object* v_ev_x27_2087_, lean_object* v_stx_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_){
_start:
{
lean_object* v_res_2096_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx(v_00_u03b1_2082_, v_00_u03b1_x27_2083_, v_typeExpr_2084_, v_typeExpr_x27_2085_, v_ev_2086_, v_ev_x27_2087_, v_stx_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
v_res_2096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2096_, 0, _res.v0);
}
lean_dec(v_a_2094_);
lean_dec_ref(v_a_2093_);
lean_dec(v_a_2092_);
lean_dec_ref(v_a_2091_);
lean_dec(v_a_2090_);
lean_dec_ref(v_a_2089_);
return v_res_2096_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_object* v_00_u03b1_2097_, lean_object* v_c_2098_, lean_object* v_f_2099_, lean_object* v_x_2100_){
_start:
{
lean_object* v_fst_2101_; lean_object* v_snd_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2113_; 
v_fst_2101_ = lean_ctor_get(v_x_2100_, 0);
v_snd_2102_ = lean_ctor_get(v_x_2100_, 1);
v_isSharedCheck_2113_ = !lean_is_exclusive(v_x_2100_);
if (v_isSharedCheck_2113_ == 0)
{
v___x_2104_ = v_x_2100_;
v_isShared_2105_ = v_isSharedCheck_2113_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_snd_2102_);
lean_inc(v_fst_2101_);
lean_dec(v_x_2100_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2113_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
v___x_2106_ = lean_apply_1(v_f_2099_, v_fst_2101_);
v___x_2107_ = lean_box(0);
v___x_2108_ = l_Lean_Expr_const___override(v_c_2098_, v___x_2107_);
v___x_2109_ = l_Lean_Expr_app___override(v___x_2108_, v_snd_2102_);
if (v_isShared_2105_ == 0)
{
lean_ctor_set(v___x_2104_, 1, v___x_2109_);
lean_ctor_set(v___x_2104_, 0, v___x_2106_);
v___x_2111_ = v___x_2104_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2106_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v___x_2109_);
v___x_2111_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
return v___x_2111_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1(uint8_t v_v_2114_){
_start:
{
lean_object* v___x_2115_; 
v___x_2115_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_2115_, 0, v_v_2114_);
return v___x_2115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1___boxed(lean_object* v_v_2116_){
_start:
{
uint8_t v_v_boxed_2117_; lean_object* v_res_2118_; 
v_v_boxed_2117_ = lean_unbox(v_v_2116_);
v_res_2118_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__1(v_v_boxed_2117_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__2(lean_object* v_v_2119_){
_start:
{
lean_object* v___x_2120_; 
v___x_2120_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2120_, 0, v_v_2119_);
return v___x_2120_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__3(lean_object* v_v_2121_){
_start:
{
lean_object* v___x_2122_; 
v___x_2122_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_2122_, 0, v_v_2121_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__4(lean_object* v_v_2123_){
_start:
{
lean_object* v___x_2124_; 
v___x_2124_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2124_, 0, v_v_2123_);
return v___x_2124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__5(lean_object* v_v_2125_){
_start:
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_2126_, 0, v_v_2125_);
return v___x_2126_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx(lean_object* v_stx_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_){
_start:
{
lean_object* v___f_2166_; lean_object* v___f_2167_; lean_object* v___f_2168_; lean_object* v___f_2169_; lean_object* v___f_2170_; lean_object* v___x_2171_; lean_object* v___y_2172_; uint8_t v___y_2173_; 
v___f_2166_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__0));
v___f_2167_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__1));
v___f_2168_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__2));
v___f_2169_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__3));
v___f_2170_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__4));
v___x_2171_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2162_, v_a_2164_);
v___y_2172_ = _res.v0;
v___y_2173_ = _res.v1;
}
if (v___y_2173_ == 0)
{
lean_object* v___y_2174_; uint8_t v___y_2175_; 
lean_inc(v_stx_2158_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx(v_stx_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v___y_2174_ = _res.v0;
v___y_2175_ = _res.v1;
}
if (v___y_2175_ == 0)
{
lean_object* v___x_2176_; uint8_t v_tag_2177_; 
lean_dec(v___y_2172_);
lean_dec(v_stx_2158_);
v___x_2176_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_box(0), v___x_2171_, v___f_2166_, v___y_2174_);
v_tag_2177_ = 0;
struct lean_results_1 _res = {v___x_2176_, v_tag_2177_};
return _res;
}
else
{
lean_object* v___x_2178_; uint8_t v___x_2179_; 
lean_inc(v___y_2174_);
v___x_2178_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2178_, 0, v___y_2174_);
v___x_2179_ = l_Lean_Exception_isInterrupt(v___y_2174_);
if (v___x_2179_ == 0)
{
uint8_t v___x_2180_; 
v___x_2180_ = l_Lean_Exception_isRuntime(v___y_2174_);
if (v___x_2180_ == 0)
{
lean_object* v___y_2181_; uint8_t v___y_2182_; 
lean_dec_ref_known(v___x_2178_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2172_, v_a_2162_, v_a_2164_);
v___y_2181_ = _res.v0;
v___y_2182_ = _res.v1;
}
if (v___y_2182_ == 0)
{
lean_object* v___x_2183_; lean_object* v___y_2184_; uint8_t v___y_2185_; 
lean_dec(v___y_2181_);
v___x_2183_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2162_, v_a_2164_);
v___y_2184_ = _res.v0;
v___y_2185_ = _res.v1;
}
if (v___y_2185_ == 0)
{
lean_object* v___y_2186_; uint8_t v___y_2187_; 
lean_inc(v_stx_2158_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx(v_stx_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v___y_2186_ = _res.v0;
v___y_2187_ = _res.v1;
}
if (v___y_2187_ == 0)
{
lean_object* v___x_2188_; uint8_t v_tag_2189_; 
lean_dec(v___y_2184_);
lean_dec(v_stx_2158_);
v___x_2188_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_box(0), v___x_2183_, v___f_2167_, v___y_2186_);
v_tag_2189_ = 0;
struct lean_results_1 _res = {v___x_2188_, v_tag_2189_};
return _res;
}
else
{
lean_object* v___x_2190_; uint8_t v___x_2191_; 
lean_inc(v___y_2186_);
v___x_2190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2190_, 0, v___y_2186_);
v___x_2191_ = l_Lean_Exception_isInterrupt(v___y_2186_);
if (v___x_2191_ == 0)
{
uint8_t v___x_2192_; 
v___x_2192_ = l_Lean_Exception_isRuntime(v___y_2186_);
if (v___x_2192_ == 0)
{
lean_object* v___y_2193_; uint8_t v___y_2194_; 
lean_dec_ref_known(v___x_2190_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2184_, v_a_2162_, v_a_2164_);
v___y_2193_ = _res.v0;
v___y_2194_ = _res.v1;
}
if (v___y_2194_ == 0)
{
lean_object* v___x_2195_; lean_object* v___y_2196_; uint8_t v___y_2197_; 
lean_dec(v___y_2193_);
v___x_2195_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2162_, v_a_2164_);
v___y_2196_ = _res.v0;
v___y_2197_ = _res.v1;
}
if (v___y_2197_ == 0)
{
lean_object* v___y_2198_; uint8_t v___y_2199_; 
lean_inc(v_stx_2158_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx(v_stx_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v___y_2198_ = _res.v0;
v___y_2199_ = _res.v1;
}
if (v___y_2199_ == 0)
{
lean_object* v___x_2200_; uint8_t v_tag_2201_; 
lean_dec(v___y_2196_);
lean_dec(v_stx_2158_);
v___x_2200_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_box(0), v___x_2195_, v___f_2168_, v___y_2198_);
v_tag_2201_ = 0;
struct lean_results_1 _res = {v___x_2200_, v_tag_2201_};
return _res;
}
else
{
lean_object* v___x_2202_; uint8_t v___x_2203_; 
lean_inc(v___y_2198_);
v___x_2202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2202_, 0, v___y_2198_);
v___x_2203_ = l_Lean_Exception_isInterrupt(v___y_2198_);
if (v___x_2203_ == 0)
{
uint8_t v___x_2204_; 
v___x_2204_ = l_Lean_Exception_isRuntime(v___y_2198_);
if (v___x_2204_ == 0)
{
lean_object* v___y_2205_; uint8_t v___y_2206_; 
lean_dec_ref_known(v___x_2202_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2196_, v_a_2162_, v_a_2164_);
v___y_2205_ = _res.v0;
v___y_2206_ = _res.v1;
}
if (v___y_2206_ == 0)
{
lean_object* v___x_2207_; lean_object* v___y_2208_; uint8_t v___y_2209_; 
lean_dec(v___y_2205_);
v___x_2207_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2162_, v_a_2164_);
v___y_2208_ = _res.v0;
v___y_2209_ = _res.v1;
}
if (v___y_2209_ == 0)
{
lean_object* v___y_2210_; uint8_t v___y_2211_; 
lean_inc(v_stx_2158_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx(v_stx_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v___y_2210_ = _res.v0;
v___y_2211_ = _res.v1;
}
if (v___y_2211_ == 0)
{
lean_object* v___x_2212_; uint8_t v_tag_2213_; 
lean_dec(v___y_2208_);
lean_dec(v_stx_2158_);
v___x_2212_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_box(0), v___x_2207_, v___f_2169_, v___y_2210_);
v_tag_2213_ = 0;
struct lean_results_1 _res = {v___x_2212_, v_tag_2213_};
return _res;
}
else
{
lean_object* v___x_2214_; uint8_t v___x_2215_; 
lean_inc(v___y_2210_);
v___x_2214_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2214_, 0, v___y_2210_);
v___x_2215_ = l_Lean_Exception_isInterrupt(v___y_2210_);
if (v___x_2215_ == 0)
{
uint8_t v___x_2216_; 
v___x_2216_ = l_Lean_Exception_isRuntime(v___y_2210_);
if (v___x_2216_ == 0)
{
lean_object* v___y_2217_; uint8_t v___y_2218_; 
lean_dec_ref_known(v___x_2214_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2208_, v_a_2162_, v_a_2164_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
lean_object* v___x_2219_; lean_object* v___y_2220_; uint8_t v___y_2221_; 
lean_dec(v___y_2217_);
v___x_2219_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15));
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2162_, v_a_2164_);
v___y_2220_ = _res.v0;
v___y_2221_ = _res.v1;
}
if (v___y_2221_ == 0)
{
lean_object* v___y_2222_; uint8_t v___y_2223_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx(v_stx_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_);
v___y_2222_ = _res.v0;
v___y_2223_ = _res.v1;
}
if (v___y_2223_ == 0)
{
lean_object* v___x_2224_; uint8_t v_tag_2225_; 
lean_dec(v___y_2220_);
v___x_2224_ = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___lam__0(lean_box(0), v___x_2219_, v___f_2170_, v___y_2222_);
v_tag_2225_ = 0;
struct lean_results_1 _res = {v___x_2224_, v_tag_2225_};
return _res;
}
else
{
lean_object* v___x_2226_; uint8_t v___x_2227_; 
lean_inc(v___y_2222_);
v___x_2226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2226_, 0, v___y_2222_);
v___x_2227_ = l_Lean_Exception_isInterrupt(v___y_2222_);
if (v___x_2227_ == 0)
{
uint8_t v___x_2228_; 
v___x_2228_ = l_Lean_Exception_isRuntime(v___y_2222_);
if (v___x_2228_ == 0)
{
lean_object* v___y_2229_; uint8_t v___y_2230_; 
lean_dec_ref_known(v___x_2226_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2220_, v_a_2162_, v_a_2164_);
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
if (v___y_2230_ == 0)
{
lean_dec(v___y_2229_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_ConfigEval_EvalTerm_evalBoolStx_spec__0___redArg();
}
else
{
uint8_t v_tag_2233_; 
v_tag_2233_ = 1;
struct lean_results_1 _res = {v___y_2229_, v_tag_2233_};
return _res;
}
}
else
{
lean_dec(v___y_2220_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2226_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2226_);
lean_dec_ref(v___x_2226_);
return _res;
}
}
else
{
lean_dec(v___y_2222_);
lean_dec(v___y_2220_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2226_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2226_);
lean_dec_ref(v___x_2226_);
return _res;
}
}
}
else
{
uint8_t v_tag_2234_; 
lean_dec(v_stx_2158_);
v_tag_2234_ = 1;
struct lean_results_1 _res = {v___y_2220_, v_tag_2234_};
return _res;
}
}
else
{
uint8_t v_tag_2235_; 
lean_dec(v_stx_2158_);
v_tag_2235_ = 1;
struct lean_results_1 _res = {v___y_2217_, v_tag_2235_};
return _res;
}
}
else
{
lean_dec(v___y_2208_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2214_);
lean_dec_ref(v___x_2214_);
return _res;
}
}
else
{
lean_dec(v___y_2210_);
lean_dec(v___y_2208_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2214_);
lean_dec_ref(v___x_2214_);
return _res;
}
}
}
else
{
uint8_t v_tag_2236_; 
lean_dec(v_stx_2158_);
v_tag_2236_ = 1;
struct lean_results_1 _res = {v___y_2208_, v_tag_2236_};
return _res;
}
}
else
{
uint8_t v_tag_2237_; 
lean_dec(v_stx_2158_);
v_tag_2237_ = 1;
struct lean_results_1 _res = {v___y_2205_, v_tag_2237_};
return _res;
}
}
else
{
lean_dec(v___y_2196_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2202_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2202_);
lean_dec_ref(v___x_2202_);
return _res;
}
}
else
{
lean_dec(v___y_2198_);
lean_dec(v___y_2196_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2202_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2202_);
lean_dec_ref(v___x_2202_);
return _res;
}
}
}
else
{
uint8_t v_tag_2238_; 
lean_dec(v_stx_2158_);
v_tag_2238_ = 1;
struct lean_results_1 _res = {v___y_2196_, v_tag_2238_};
return _res;
}
}
else
{
uint8_t v_tag_2239_; 
lean_dec(v_stx_2158_);
v_tag_2239_ = 1;
struct lean_results_1 _res = {v___y_2193_, v_tag_2239_};
return _res;
}
}
else
{
lean_dec(v___y_2184_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2190_);
lean_dec_ref(v___x_2190_);
return _res;
}
}
else
{
lean_dec(v___y_2186_);
lean_dec(v___y_2184_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2190_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2190_);
lean_dec_ref(v___x_2190_);
return _res;
}
}
}
else
{
uint8_t v_tag_2240_; 
lean_dec(v_stx_2158_);
v_tag_2240_ = 1;
struct lean_results_1 _res = {v___y_2184_, v_tag_2240_};
return _res;
}
}
else
{
uint8_t v_tag_2241_; 
lean_dec(v_stx_2158_);
v_tag_2241_ = 1;
struct lean_results_1 _res = {v___y_2181_, v_tag_2241_};
return _res;
}
}
else
{
lean_dec(v___y_2172_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2178_);
lean_dec_ref(v___x_2178_);
return _res;
}
}
else
{
lean_dec(v___y_2174_);
lean_dec(v___y_2172_);
lean_dec(v_stx_2158_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2178_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2178_);
lean_dec_ref(v___x_2178_);
return _res;
}
}
}
else
{
uint8_t v_tag_2242_; 
lean_dec(v_stx_2158_);
v_tag_2242_ = 1;
struct lean_results_1 _res = {v___y_2172_, v_tag_2242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___boxed(lean_object* v_stx_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_){
_start:
{
lean_object* v_res_2251_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx(v_stx_2243_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_);
v_res_2251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2251_, 0, _res.v0);
}
lean_dec(v_a_2249_);
lean_dec_ref(v_a_2248_);
lean_dec(v_a_2247_);
lean_dec_ref(v_a_2246_);
lean_dec(v_a_2245_);
lean_dec_ref(v_a_2244_);
return v_res_2251_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1(void){
_start:
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
v___x_2253_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__2);
v___x_2254_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__0));
v___x_2255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
lean_ctor_set(v___x_2255_, 1, v___x_2253_);
return v___x_2255_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instBool(void){
_start:
{
lean_object* v___x_2256_; 
v___x_2256_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instBool___closed__1);
return v___x_2256_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1(void){
_start:
{
lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; 
v___x_2258_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__2);
v___x_2259_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__0));
v___x_2260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2260_, 0, v___x_2259_);
lean_ctor_set(v___x_2260_, 1, v___x_2258_);
return v___x_2260_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instNat(void){
_start:
{
lean_object* v___x_2261_; 
v___x_2261_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instNat___closed__1);
return v___x_2261_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1(void){
_start:
{
lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; 
v___x_2263_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__2);
v___x_2264_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__0));
v___x_2265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2265_, 0, v___x_2264_);
lean_ctor_set(v___x_2265_, 1, v___x_2263_);
return v___x_2265_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instInt(void){
_start:
{
lean_object* v___x_2266_; 
v___x_2266_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instInt___closed__1);
return v___x_2266_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1(void){
_start:
{
lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; 
v___x_2268_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__2);
v___x_2269_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__0));
v___x_2270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2270_, 0, v___x_2269_);
lean_ctor_set(v___x_2270_, 1, v___x_2268_);
return v___x_2270_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instString(void){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instString___closed__1);
return v___x_2271_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1(void){
_start:
{
lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; 
v___x_2273_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__2);
v___x_2274_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__0));
v___x_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2275_, 0, v___x_2274_);
lean_ctor_set(v___x_2275_, 1, v___x_2273_);
return v___x_2275_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instName(void){
_start:
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instName___closed__1);
return v___x_2276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instOption___redArg(lean_object* v_inst_2277_){
_start:
{
lean_object* v_evalTerm_2278_; lean_object* v_typeExpr_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2289_; 
v_evalTerm_2278_ = lean_ctor_get(v_inst_2277_, 0);
v_typeExpr_2279_ = lean_ctor_get(v_inst_2277_, 1);
v_isSharedCheck_2289_ = !lean_is_exclusive(v_inst_2277_);
if (v_isSharedCheck_2289_ == 0)
{
v___x_2281_ = v_inst_2277_;
v_isShared_2282_ = v_isSharedCheck_2289_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_typeExpr_2279_);
lean_inc(v_evalTerm_2278_);
lean_dec(v_inst_2277_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2289_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2287_; 
lean_inc_ref(v_typeExpr_2279_);
v___x_2283_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___boxed), 11, 3);
lean_closure_set(v___x_2283_, 0, lean_box(0));
lean_closure_set(v___x_2283_, 1, v_typeExpr_2279_);
lean_closure_set(v___x_2283_, 2, v_evalTerm_2278_);
v___x_2284_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2);
v___x_2285_ = l_Lean_Expr_app___override(v___x_2284_, v_typeExpr_2279_);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 1, v___x_2285_);
lean_ctor_set(v___x_2281_, 0, v___x_2283_);
v___x_2287_ = v___x_2281_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v___x_2285_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instOption(lean_object* v_00_u03b1_2290_, lean_object* v_inst_2291_){
_start:
{
lean_object* v___x_2292_; 
v___x_2292_ = l_Lean_Elab_ConfigEval_EvalTerm_instOption___redArg(v_inst_2291_);
return v___x_2292_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instList___redArg(lean_object* v_inst_2293_){
_start:
{
lean_object* v_evalTerm_2294_; lean_object* v_typeExpr_2295_; lean_object* v___x_2297_; uint8_t v_isShared_2298_; uint8_t v_isSharedCheck_2305_; 
v_evalTerm_2294_ = lean_ctor_get(v_inst_2293_, 0);
v_typeExpr_2295_ = lean_ctor_get(v_inst_2293_, 1);
v_isSharedCheck_2305_ = !lean_is_exclusive(v_inst_2293_);
if (v_isSharedCheck_2305_ == 0)
{
v___x_2297_ = v_inst_2293_;
v_isShared_2298_ = v_isSharedCheck_2305_;
goto v_resetjp_2296_;
}
else
{
lean_inc(v_typeExpr_2295_);
lean_inc(v_evalTerm_2294_);
lean_dec(v_inst_2293_);
v___x_2297_ = lean_box(0);
v_isShared_2298_ = v_isSharedCheck_2305_;
goto v_resetjp_2296_;
}
v_resetjp_2296_:
{
lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2303_; 
lean_inc_ref(v_typeExpr_2295_);
v___x_2299_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___boxed), 11, 3);
lean_closure_set(v___x_2299_, 0, lean_box(0));
lean_closure_set(v___x_2299_, 1, v_typeExpr_2295_);
lean_closure_set(v___x_2299_, 2, v_evalTerm_2294_);
v___x_2300_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1);
v___x_2301_ = l_Lean_Expr_app___override(v___x_2300_, v_typeExpr_2295_);
if (v_isShared_2298_ == 0)
{
lean_ctor_set(v___x_2297_, 1, v___x_2301_);
lean_ctor_set(v___x_2297_, 0, v___x_2299_);
v___x_2303_ = v___x_2297_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v___x_2299_);
lean_ctor_set(v_reuseFailAlloc_2304_, 1, v___x_2301_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instList(lean_object* v_00_u03b1_2306_, lean_object* v_inst_2307_){
_start:
{
lean_object* v___x_2308_; 
v___x_2308_ = l_Lean_Elab_ConfigEval_EvalTerm_instList___redArg(v_inst_2307_);
return v___x_2308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instArray___redArg(lean_object* v_inst_2309_){
_start:
{
lean_object* v_evalTerm_2310_; lean_object* v_typeExpr_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2321_; 
v_evalTerm_2310_ = lean_ctor_get(v_inst_2309_, 0);
v_typeExpr_2311_ = lean_ctor_get(v_inst_2309_, 1);
v_isSharedCheck_2321_ = !lean_is_exclusive(v_inst_2309_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2313_ = v_inst_2309_;
v_isShared_2314_ = v_isSharedCheck_2321_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_typeExpr_2311_);
lean_inc(v_evalTerm_2310_);
lean_dec(v_inst_2309_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2321_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2319_; 
lean_inc_ref(v_typeExpr_2311_);
v___x_2315_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___boxed), 11, 3);
lean_closure_set(v___x_2315_, 0, lean_box(0));
lean_closure_set(v___x_2315_, 1, v_typeExpr_2311_);
lean_closure_set(v___x_2315_, 2, v_evalTerm_2310_);
v___x_2316_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2);
v___x_2317_ = l_Lean_Expr_app___override(v___x_2316_, v_typeExpr_2311_);
if (v_isShared_2314_ == 0)
{
lean_ctor_set(v___x_2313_, 1, v___x_2317_);
lean_ctor_set(v___x_2313_, 0, v___x_2315_);
v___x_2319_ = v___x_2313_;
goto v_reusejp_2318_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v___x_2315_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v___x_2317_);
v___x_2319_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2318_;
}
v_reusejp_2318_:
{
return v___x_2319_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instArray(lean_object* v_00_u03b1_2322_, lean_object* v_inst_2323_){
_start:
{
lean_object* v___x_2324_; 
v___x_2324_ = l_Lean_Elab_ConfigEval_EvalTerm_instArray___redArg(v_inst_2323_);
return v___x_2324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instProd___redArg(lean_object* v_inst_2325_, lean_object* v_inst_2326_){
_start:
{
lean_object* v_evalTerm_2327_; lean_object* v_typeExpr_2328_; lean_object* v_evalTerm_2329_; lean_object* v_typeExpr_2330_; lean_object* v___x_2332_; uint8_t v_isShared_2333_; uint8_t v_isSharedCheck_2340_; 
v_evalTerm_2327_ = lean_ctor_get(v_inst_2325_, 0);
lean_inc_ref(v_evalTerm_2327_);
v_typeExpr_2328_ = lean_ctor_get(v_inst_2325_, 1);
lean_inc_ref(v_typeExpr_2328_);
lean_dec_ref(v_inst_2325_);
v_evalTerm_2329_ = lean_ctor_get(v_inst_2326_, 0);
v_typeExpr_2330_ = lean_ctor_get(v_inst_2326_, 1);
v_isSharedCheck_2340_ = !lean_is_exclusive(v_inst_2326_);
if (v_isSharedCheck_2340_ == 0)
{
v___x_2332_ = v_inst_2326_;
v_isShared_2333_ = v_isSharedCheck_2340_;
goto v_resetjp_2331_;
}
else
{
lean_inc(v_typeExpr_2330_);
lean_inc(v_evalTerm_2329_);
lean_dec(v_inst_2326_);
v___x_2332_ = lean_box(0);
v_isShared_2333_ = v_isSharedCheck_2340_;
goto v_resetjp_2331_;
}
v_resetjp_2331_:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2338_; 
lean_inc_ref(v_typeExpr_2330_);
lean_inc_ref(v_typeExpr_2328_);
v___x_2334_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___boxed), 14, 6);
lean_closure_set(v___x_2334_, 0, lean_box(0));
lean_closure_set(v___x_2334_, 1, lean_box(0));
lean_closure_set(v___x_2334_, 2, v_typeExpr_2328_);
lean_closure_set(v___x_2334_, 3, v_typeExpr_2330_);
lean_closure_set(v___x_2334_, 4, v_evalTerm_2327_);
lean_closure_set(v___x_2334_, 5, v_evalTerm_2329_);
v___x_2335_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalProdStx___redArg___closed__3);
v___x_2336_ = l_Lean_mkAppB(v___x_2335_, v_typeExpr_2328_, v_typeExpr_2330_);
if (v_isShared_2333_ == 0)
{
lean_ctor_set(v___x_2332_, 1, v___x_2336_);
lean_ctor_set(v___x_2332_, 0, v___x_2334_);
v___x_2338_ = v___x_2332_;
goto v_reusejp_2337_;
}
else
{
lean_object* v_reuseFailAlloc_2339_; 
v_reuseFailAlloc_2339_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2339_, 0, v___x_2334_);
lean_ctor_set(v_reuseFailAlloc_2339_, 1, v___x_2336_);
v___x_2338_ = v_reuseFailAlloc_2339_;
goto v_reusejp_2337_;
}
v_reusejp_2337_:
{
return v___x_2338_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalTerm_instProd(lean_object* v_00_u03b1_2341_, lean_object* v_00_u03b1_x27_2342_, lean_object* v_inst_2343_, lean_object* v_inst_2344_){
_start:
{
lean_object* v___x_2345_; 
v___x_2345_ = l_Lean_Elab_ConfigEval_EvalTerm_instProd___redArg(v_inst_2343_, v_inst_2344_);
return v___x_2345_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2(void){
_start:
{
lean_object* v___x_2350_; lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2350_ = lean_box(0);
v___x_2351_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1));
v___x_2352_ = l_Lean_Expr_const___override(v___x_2351_, v___x_2350_);
return v___x_2352_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3(void){
_start:
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v___x_2353_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__2);
v___x_2354_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__0));
v___x_2355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2355_, 0, v___x_2354_);
lean_ctor_set(v___x_2355_, 1, v___x_2353_);
return v___x_2355_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue(void){
_start:
{
lean_object* v___x_2356_; 
v___x_2356_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__3);
return v___x_2356_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v___x_2357_ = lean_box(0);
v___x_2358_ = l_Lean_Elab_ConfigEval_unsupportedExprExceptionId;
v___x_2359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2359_, 0, v___x_2358_);
lean_ctor_set(v___x_2359_, 1, v___x_2357_);
return v___x_2359_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg(){
_start:
{
lean_object* v___x_2361_; uint8_t v_tag_2362_; 
v___x_2361_ = lean_obj_once(&l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0, &l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___closed__0);
v_tag_2362_ = 1;
struct lean_results_1 _res = {v___x_2361_, v_tag_2362_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg___boxed(lean_object* v___y_2363_){
_start:
{
lean_object* v_res_2364_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
v_res_2364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2364_, 0, _res.v0);
}
return v_res_2364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0(lean_object* v_00_u03b1_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_){
_start:
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___boxed(lean_object* v_00_u03b1_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v_res_2379_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0(v_00_u03b1_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_);
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
lean_dec(v___y_2375_);
lean_dec_ref(v___y_2374_);
return v_res_2379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore(lean_object* v_e_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_, lean_object* v_a_2384_){
_start:
{
lean_object* v___x_2386_; lean_object* v___x_2387_; uint8_t v___x_2388_; 
v___x_2386_ = l_Lean_Expr_cleanupAnnotations(v_e_2380_);
v___x_2387_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__8));
v___x_2388_ = l_Lean_Expr_isConstOf(v___x_2386_, v___x_2387_);
if (v___x_2388_ == 0)
{
lean_object* v___x_2389_; uint8_t v___x_2390_; 
v___x_2389_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__5));
v___x_2390_ = l_Lean_Expr_isConstOf(v___x_2386_, v___x_2389_);
lean_dec_ref(v___x_2386_);
if (v___x_2390_ == 0)
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
uint8_t v_tag_2393_; lean_object* v___x_2394_; 
v_tag_2393_ = 0;
v___x_2394_ = lean_box(v___x_2390_);
struct lean_results_1 _res = {v___x_2394_, v_tag_2393_};
return _res;
}
}
else
{
uint8_t v___x_2395_; uint8_t v_tag_2396_; lean_object* v___x_2397_; 
lean_dec_ref(v___x_2386_);
v___x_2395_ = 0;
v_tag_2396_ = 0;
v___x_2397_ = lean_box(v___x_2395_);
struct lean_results_1 _res = {v___x_2397_, v_tag_2396_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore___boxed(lean_object* v_e_2398_, lean_object* v_a_2399_, lean_object* v_a_2400_, lean_object* v_a_2401_, lean_object* v_a_2402_, lean_object* v_a_2403_){
_start:
{
lean_object* v_res_2404_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore(v_e_2398_, v_a_2399_, v_a_2400_, v_a_2401_, v_a_2402_);
v_res_2404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2404_, 0, _res.v0);
}
lean_dec(v_a_2402_);
lean_dec_ref(v_a_2401_);
lean_dec(v_a_2400_);
lean_dec_ref(v_a_2399_);
lean_dec_ref(v_e_2398_);
return v_res_2404_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2(void){
_start:
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2407_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__1));
v___x_2408_ = l_Lean_stringToMessageData(v___x_2407_);
return v___x_2408_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3(void){
_start:
{
uint8_t v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; 
v___x_2409_ = 0;
v___x_2410_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__1));
v___x_2411_ = l_Lean_MessageData_ofConstName(v___x_2410_, v___x_2409_);
return v___x_2411_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4(void){
_start:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; 
v___x_2412_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__3);
v___x_2413_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2413_);
lean_ctor_set(v___x_2414_, 1, v___x_2412_);
return v___x_2414_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6(void){
_start:
{
lean_object* v___x_2416_; lean_object* v___x_2417_; 
v___x_2416_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__5));
v___x_2417_ = l_Lean_stringToMessageData(v___x_2416_);
return v___x_2417_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7(void){
_start:
{
lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; 
v___x_2418_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2419_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__4);
v___x_2420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2420_, 0, v___x_2419_);
lean_ctor_set(v___x_2420_, 1, v___x_2418_);
return v___x_2420_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(lean_object* v_e_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_){
_start:
{
lean_object* v___x_2427_; lean_object* v___x_2428_; 
v___x_2427_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__0));
v___x_2428_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__7);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2427_, v_e_2421_, v___x_2428_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___boxed(lean_object* v_e_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_){
_start:
{
lean_object* v_res_2437_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v_e_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_);
v_res_2437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2437_, 0, _res.v0);
}
lean_dec(v_a_2435_);
lean_dec_ref(v_a_2434_);
lean_dec(v_a_2433_);
lean_dec_ref(v_a_2432_);
return v_res_2437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(lean_object* v_e_2438_){
_start:
{
lean_object* v___x_2440_; 
v___x_2440_ = l_Lean_Expr_nat_x3f(v_e_2438_);
if (!lean_is_scalar(v___x_2440_))
{
lean_object* v_val_2446_; uint8_t v_tag_2447_; 
lean_dec_ref(v_e_2438_);
v_val_2446_ = lean_ctor_get(v___x_2440_, 0);
lean_inc(v_val_2446_);
lean_dec_ref_known(v___x_2440_, 1);
v_tag_2447_ = 0;
struct lean_results_1 _res = {v_val_2446_, v_tag_2447_};
return _res;
}
else
{
lean_object* v___x_2441_; 
v___x_2441_ = l_Lean_Expr_rawNatLit_x3f(v_e_2438_);
if (!lean_is_scalar(v___x_2441_))
{
lean_object* v_val_2444_; uint8_t v_tag_2445_; 
v_val_2444_ = lean_ctor_get(v___x_2441_, 0);
lean_inc(v_val_2444_);
lean_dec_ref_known(v___x_2441_, 1);
v_tag_2445_ = 0;
struct lean_results_1 _res = {v_val_2444_, v_tag_2445_};
return _res;
}
else
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg___boxed(lean_object* v_e_2448_, lean_object* v_a_2449_){
_start:
{
lean_object* v_res_2450_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(v_e_2448_);
v_res_2450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2450_, 0, _res.v0);
}
return v_res_2450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore(lean_object* v_e_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(v_e_2451_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___boxed(lean_object* v_e_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_){
_start:
{
lean_object* v_res_2465_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore(v_e_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_);
v_res_2465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2465_, 0, _res.v0);
}
lean_dec(v_a_2463_);
lean_dec_ref(v_a_2462_);
lean_dec(v_a_2461_);
lean_dec_ref(v_a_2460_);
return v_res_2465_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1(void){
_start:
{
uint8_t v___x_2467_; lean_object* v___x_2468_; lean_object* v___x_2469_; 
v___x_2467_ = 0;
v___x_2468_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__1));
v___x_2469_ = l_Lean_MessageData_ofConstName(v___x_2468_, v___x_2467_);
return v___x_2469_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2(void){
_start:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2470_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__1);
v___x_2471_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2472_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2472_, 0, v___x_2471_);
lean_ctor_set(v___x_2472_, 1, v___x_2470_);
return v___x_2472_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3(void){
_start:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
v___x_2473_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2474_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__2);
v___x_2475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
lean_ctor_set(v___x_2475_, 1, v___x_2473_);
return v___x_2475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(lean_object* v_e_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v___x_2482_; lean_object* v___x_2483_; 
v___x_2482_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__0));
v___x_2483_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___closed__3);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2482_, v_e_2476_, v___x_2483_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr___boxed(lean_object* v_e_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_){
_start:
{
lean_object* v_res_2492_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v_e_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_);
v_res_2492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2492_, 0, _res.v0);
}
lean_dec(v_a_2490_);
lean_dec_ref(v_a_2489_);
lean_dec(v_a_2488_);
lean_dec_ref(v_a_2487_);
return v_res_2492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(lean_object* v_msg_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_){
_start:
{
lean_object* v_ref_2499_; lean_object* v___y_2500_; uint8_t v___y_2501_; lean_object* v___x_2502_; uint8_t v_tag_2503_; 
v_ref_2499_ = lean_ctor_get(v___y_2496_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_ConfigEval_EvalTerm_evalNameStx_spec__0_spec__0_spec__4_spec__8(v_msg_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_);
v___y_2500_ = _res.v0;
v___y_2501_ = _res.v1;
}
lean_inc(v_ref_2499_);
v___x_2502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2502_, 0, v_ref_2499_);
lean_ctor_set(v___x_2502_, 1, v___y_2500_);
v_tag_2503_ = 1;
struct lean_results_1 _res = {v___x_2502_, v_tag_2503_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg___boxed(lean_object* v_msg_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_){
_start:
{
lean_object* v_res_2510_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(v_msg_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
v_res_2510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2510_, 0, _res.v0);
}
lean_dec(v___y_2508_);
lean_dec_ref(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
return v_res_2510_;
}
}
static lean_object* _init_l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2512_; lean_object* v___x_2513_; 
v___x_2512_ = ((lean_object*)(l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__0));
v___x_2513_ = l_Lean_stringToMessageData(v___x_2512_);
return v___x_2513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg(lean_object* v_x_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
if (!lean_is_scalar(v_x_2514_))
{
lean_object* v_val_2523_; uint8_t v_tag_2524_; 
v_val_2523_ = lean_ctor_get(v_x_2514_, 0);
v_tag_2524_ = 0;
lean_inc(v_val_2523_);
struct lean_results_1 _res = {v_val_2523_, v_tag_2524_};
return _res;
}
else
{
lean_object* v___x_2520_; 
v___x_2520_ = lean_obj_once(&l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1, &l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1_once, _init_l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___closed__1);
return l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(v___x_2520_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_);
}
}
}
LEAN_EXPORT lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg___boxed(lean_object* v_x_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_){
_start:
{
lean_object* v_res_2531_; 
{
struct lean_results_1 _res = l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg(v_x_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v_res_2531_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2531_, 0, _res.v0);
}
lean_dec(v___y_2529_);
lean_dec_ref(v___y_2528_);
lean_dec(v___y_2527_);
lean_dec_ref(v___y_2526_);
lean_dec(v_x_2525_);
return v_res_2531_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore(lean_object* v_e_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_){
_start:
{
lean_object* v___x_2545_; lean_object* v___y_2546_; uint8_t v___y_2547_; 
v___x_2545_ = l_Lean_Expr_int_x3f(v_e_2539_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2541_, v_a_2543_);
v___y_2546_ = _res.v0;
v___y_2547_ = _res.v1;
}
if (v___y_2547_ == 0)
{
lean_object* v___y_2548_; uint8_t v___y_2549_; 
{
struct lean_results_1 _res = l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg(v___x_2545_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_);
v___y_2548_ = _res.v0;
v___y_2549_ = _res.v1;
}
lean_dec(v___x_2545_);
if (v___y_2549_ == 0)
{
lean_dec(v___y_2546_);
lean_dec_ref(v_e_2539_);
struct lean_results_1 _res = {v___y_2548_, v___y_2549_};
return _res;
}
else
{
uint8_t v___x_2550_; 
v___x_2550_ = l_Lean_Exception_isInterrupt(v___y_2548_);
if (v___x_2550_ == 0)
{
uint8_t v___x_2551_; 
lean_inc(v___y_2548_);
v___x_2551_ = l_Lean_Exception_isRuntime(v___y_2548_);
if (v___x_2551_ == 0)
{
lean_object* v___y_2552_; uint8_t v___y_2553_; 
lean_dec(v___y_2548_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2546_, v_a_2541_, v_a_2543_);
v___y_2552_ = _res.v0;
v___y_2553_ = _res.v1;
}
if (v___y_2553_ == 0)
{
lean_object* v___y_2554_; uint8_t v___y_2555_; 
lean_dec(v___y_2552_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2541_, v_a_2543_);
v___y_2554_ = _res.v0;
v___y_2555_ = _res.v1;
}
if (v___y_2555_ == 0)
{
lean_object* v___y_2556_; uint8_t v___y_2557_; 
lean_inc_ref(v_e_2539_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(v_e_2539_);
v___y_2556_ = _res.v0;
v___y_2557_ = _res.v1;
}
if (v___y_2557_ == 0)
{
lean_object* v___x_2558_; uint8_t v_tag_2559_; 
lean_dec(v___y_2554_);
lean_dec_ref(v_e_2539_);
v___x_2558_ = lean_nat_to_int(v___y_2556_);
v_tag_2559_ = 0;
struct lean_results_1 _res = {v___x_2558_, v_tag_2559_};
return _res;
}
else
{
lean_object* v___x_2560_; uint8_t v___x_2561_; 
lean_inc(v___y_2556_);
v___x_2560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2560_, 0, v___y_2556_);
v___x_2561_ = l_Lean_Exception_isInterrupt(v___y_2556_);
if (v___x_2561_ == 0)
{
uint8_t v___x_2562_; 
v___x_2562_ = l_Lean_Exception_isRuntime(v___y_2556_);
if (v___x_2562_ == 0)
{
lean_object* v___y_2563_; uint8_t v___y_2564_; 
lean_dec_ref_known(v___x_2560_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2554_, v_a_2541_, v_a_2543_);
v___y_2563_ = _res.v0;
v___y_2564_ = _res.v1;
}
if (v___y_2564_ == 0)
{
lean_object* v___x_2565_; uint8_t v___x_2566_; 
lean_dec(v___y_2563_);
v___x_2565_ = l_Lean_Expr_cleanupAnnotations(v_e_2539_);
lean_dec_ref(v_e_2539_);
v___x_2566_ = l_Lean_Expr_isApp(v___x_2565_);
if (v___x_2566_ == 0)
{
lean_dec_ref(v___x_2565_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v_arg_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; uint8_t v___x_2572_; 
v_arg_2569_ = lean_ctor_get(v___x_2565_, 1);
lean_inc_ref(v_arg_2569_);
v___x_2570_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2565_);
lean_dec_ref(v___x_2565_);
v___x_2571_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__1));
v___x_2572_ = l_Lean_Expr_isConstOf(v___x_2570_, v___x_2571_);
if (v___x_2572_ == 0)
{
lean_object* v___x_2573_; uint8_t v___x_2574_; 
v___x_2573_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___closed__2));
v___x_2574_ = l_Lean_Expr_isConstOf(v___x_2570_, v___x_2573_);
lean_dec_ref(v___x_2570_);
if (v___x_2574_ == 0)
{
lean_dec_ref(v_arg_2569_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v___y_2577_; uint8_t v___y_2578_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v_arg_2569_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_);
v___y_2577_ = _res.v0;
v___y_2578_ = _res.v1;
}
if (v___y_2578_ == 0)
{
lean_object* v___x_2579_; uint8_t v_tag_2580_; 
v___x_2579_ = lean_nat_to_int(v___y_2577_);
v_tag_2580_ = 0;
struct lean_results_1 _res = {v___x_2579_, v_tag_2580_};
return _res;
}
else
{
uint8_t v_tag_2581_; 
v_tag_2581_ = 1;
struct lean_results_1 _res = {v___y_2577_, v_tag_2581_};
return _res;
}
}
}
else
{
lean_object* v___y_2582_; uint8_t v___y_2583_; 
lean_dec_ref(v___x_2570_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v_arg_2569_, v_a_2540_, v_a_2541_, v_a_2542_, v_a_2543_);
v___y_2582_ = _res.v0;
v___y_2583_ = _res.v1;
}
if (v___y_2583_ == 0)
{
lean_object* v___x_2584_; uint8_t v_tag_2585_; 
v___x_2584_ = lean_int_neg_succ_of_nat(v___y_2582_);
v_tag_2585_ = 0;
struct lean_results_1 _res = {v___x_2584_, v_tag_2585_};
return _res;
}
else
{
uint8_t v_tag_2586_; 
v_tag_2586_ = 1;
struct lean_results_1 _res = {v___y_2582_, v_tag_2586_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2587_; 
lean_dec_ref(v_e_2539_);
v_tag_2587_ = 1;
struct lean_results_1 _res = {v___y_2563_, v_tag_2587_};
return _res;
}
}
else
{
lean_dec(v___y_2554_);
lean_dec_ref(v_e_2539_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2560_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2560_);
lean_dec_ref(v___x_2560_);
return _res;
}
}
else
{
lean_dec(v___y_2556_);
lean_dec(v___y_2554_);
lean_dec_ref(v_e_2539_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2560_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2560_);
lean_dec_ref(v___x_2560_);
return _res;
}
}
}
else
{
uint8_t v_tag_2588_; 
lean_dec_ref(v_e_2539_);
v_tag_2588_ = 1;
struct lean_results_1 _res = {v___y_2554_, v_tag_2588_};
return _res;
}
}
else
{
uint8_t v_tag_2589_; 
lean_dec_ref(v_e_2539_);
v_tag_2589_ = 1;
struct lean_results_1 _res = {v___y_2552_, v_tag_2589_};
return _res;
}
}
else
{
lean_dec(v___y_2546_);
lean_dec_ref(v_e_2539_);
struct lean_results_1 _res = {v___y_2548_, v___y_2549_};
return _res;
}
}
else
{
lean_dec(v___y_2546_);
lean_dec_ref(v_e_2539_);
struct lean_results_1 _res = {v___y_2548_, v___y_2549_};
return _res;
}
}
}
else
{
uint8_t v_tag_2590_; 
lean_dec(v___x_2545_);
lean_dec_ref(v_e_2539_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2546_, v_tag_2590_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore___boxed(lean_object* v_e_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_){
_start:
{
lean_object* v_res_2597_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore(v_e_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_);
v_res_2597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2597_, 0, _res.v0);
}
lean_dec(v_a_2595_);
lean_dec_ref(v_a_2594_);
lean_dec(v_a_2593_);
lean_dec_ref(v_a_2592_);
return v_res_2597_;
}
}
LEAN_EXPORT struct lean_results_1 l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0(lean_object* v_00_u03b1_2598_, lean_object* v_x_2599_, lean_object* v___y_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_){
_start:
{
return l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___redArg(v_x_2599_, v___y_2600_, v___y_2601_, v___y_2602_, v___y_2603_);
}
}
LEAN_EXPORT lean_object* l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0___boxed(lean_object* v_00_u03b1_2607_, lean_object* v_x_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_, lean_object* v___y_2612_, lean_object* v___y_2613_){
_start:
{
lean_object* v_res_2614_; 
{
struct lean_results_1 _res = l_Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0(v_00_u03b1_2607_, v_x_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_);
v_res_2614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2614_, 0, _res.v0);
}
lean_dec(v___y_2612_);
lean_dec_ref(v___y_2611_);
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
lean_dec(v_x_2608_);
return v_res_2614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0(lean_object* v_00_u03b1_2615_, lean_object* v_msg_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_){
_start:
{
return l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(v_msg_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2624_, lean_object* v_msg_2625_, lean_object* v___y_2626_, lean_object* v___y_2627_, lean_object* v___y_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_){
_start:
{
lean_object* v_res_2631_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0(v_00_u03b1_2624_, v_msg_2625_, v___y_2626_, v___y_2627_, v___y_2628_, v___y_2629_);
v_res_2631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2631_, 0, _res.v0);
}
lean_dec(v___y_2629_);
lean_dec_ref(v___y_2628_);
lean_dec(v___y_2627_);
lean_dec_ref(v___y_2626_);
return v_res_2631_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1(void){
_start:
{
uint8_t v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2633_ = 0;
v___x_2634_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__1));
v___x_2635_ = l_Lean_MessageData_ofConstName(v___x_2634_, v___x_2633_);
return v___x_2635_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2(void){
_start:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2636_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__1);
v___x_2637_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2638_, 0, v___x_2637_);
lean_ctor_set(v___x_2638_, 1, v___x_2636_);
return v___x_2638_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3(void){
_start:
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v___x_2639_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2640_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__2);
v___x_2641_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2641_, 0, v___x_2640_);
lean_ctor_set(v___x_2641_, 1, v___x_2639_);
return v___x_2641_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr(lean_object* v_e_2642_, lean_object* v_a_2643_, lean_object* v_a_2644_, lean_object* v_a_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v___x_2648_; lean_object* v___x_2649_; 
v___x_2648_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__0));
v___x_2649_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___closed__3);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2648_, v_e_2642_, v___x_2649_, v_a_2643_, v_a_2644_, v_a_2645_, v_a_2646_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr___boxed(lean_object* v_e_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_){
_start:
{
lean_object* v_res_2658_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr(v_e_2652_, v_a_2653_, v_a_2654_, v_a_2655_, v_a_2656_);
v_res_2658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2658_, 0, _res.v0);
}
lean_dec(v_a_2656_);
lean_dec_ref(v_a_2655_);
lean_dec(v_a_2654_);
lean_dec_ref(v_a_2653_);
return v_res_2658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg(lean_object* v_x_2659_){
_start:
{
if (lean_ptr_tag(v_x_2659_) == 9)
{
lean_object* v_a_2661_; 
v_a_2661_ = lean_ctor_get(v_x_2659_, 0);
if (lean_ptr_tag(v_a_2661_) == 1)
{
lean_object* v_val_2662_; uint8_t v_tag_2663_; 
v_val_2662_ = lean_ctor_get(v_a_2661_, 0);
v_tag_2663_ = 0;
lean_inc_ref(v_val_2662_);
struct lean_results_1 _res = {v_val_2662_, v_tag_2663_};
return _res;
}
else
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
}
else
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg___boxed(lean_object* v_x_2668_, lean_object* v_a_2669_){
_start:
{
lean_object* v_res_2670_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg(v_x_2668_);
v_res_2670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2670_, 0, _res.v0);
}
lean_dec_ref(v_x_2668_);
return v_res_2670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore(lean_object* v_x_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg(v_x_2671_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___boxed(lean_object* v_x_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_, lean_object* v_a_2682_, lean_object* v_a_2683_, lean_object* v_a_2684_){
_start:
{
lean_object* v_res_2685_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore(v_x_2679_, v_a_2680_, v_a_2681_, v_a_2682_, v_a_2683_);
v_res_2685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2685_, 0, _res.v0);
}
lean_dec(v_a_2683_);
lean_dec_ref(v_a_2682_);
lean_dec(v_a_2681_);
lean_dec_ref(v_a_2680_);
lean_dec_ref(v_x_2679_);
return v_res_2685_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1(void){
_start:
{
uint8_t v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; 
v___x_2687_ = 0;
v___x_2688_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__1));
v___x_2689_ = l_Lean_MessageData_ofConstName(v___x_2688_, v___x_2687_);
return v___x_2689_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2(void){
_start:
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; 
v___x_2690_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__1);
v___x_2691_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2692_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2692_, 0, v___x_2691_);
lean_ctor_set(v___x_2692_, 1, v___x_2690_);
return v___x_2692_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3(void){
_start:
{
lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; 
v___x_2693_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2694_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__2);
v___x_2695_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2695_, 0, v___x_2694_);
lean_ctor_set(v___x_2695_, 1, v___x_2693_);
return v___x_2695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr(lean_object* v_e_2696_, lean_object* v_a_2697_, lean_object* v_a_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
lean_object* v___x_2702_; lean_object* v___x_2703_; 
v___x_2702_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__0));
v___x_2703_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___closed__3);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2702_, v_e_2696_, v___x_2703_, v_a_2697_, v_a_2698_, v_a_2699_, v_a_2700_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr___boxed(lean_object* v_e_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v_res_2712_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr(v_e_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_);
v_res_2712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2712_, 0, _res.v0);
}
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
lean_dec(v_a_2708_);
lean_dec_ref(v_a_2707_);
return v_res_2712_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg(lean_object* v_e_2713_){
_start:
{
lean_object* v___x_2715_; 
v___x_2715_ = l_Lean_Expr_name_x3f(v_e_2713_);
if (!lean_is_scalar(v___x_2715_))
{
lean_object* v_val_2718_; uint8_t v_tag_2719_; 
v_val_2718_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2718_);
lean_dec_ref_known(v___x_2715_, 1);
v_tag_2719_ = 0;
struct lean_results_1 _res = {v_val_2718_, v_tag_2719_};
return _res;
}
else
{
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg___boxed(lean_object* v_e_2720_, lean_object* v_a_2721_){
_start:
{
lean_object* v_res_2722_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg(v_e_2720_);
v_res_2722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2722_, 0, _res.v0);
}
return v_res_2722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore(lean_object* v_e_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg(v_e_2723_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___boxed(lean_object* v_e_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v_res_2737_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore(v_e_2731_, v_a_2732_, v_a_2733_, v_a_2734_, v_a_2735_);
v_res_2737_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2737_, 0, _res.v0);
}
lean_dec(v_a_2735_);
lean_dec_ref(v_a_2734_);
lean_dec(v_a_2733_);
lean_dec_ref(v_a_2732_);
return v_res_2737_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1(void){
_start:
{
uint8_t v___x_2739_; lean_object* v___x_2740_; lean_object* v___x_2741_; 
v___x_2739_ = 0;
v___x_2740_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__1));
v___x_2741_ = l_Lean_MessageData_ofConstName(v___x_2740_, v___x_2739_);
return v___x_2741_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2(void){
_start:
{
lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v___x_2742_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__1);
v___x_2743_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2744_, 0, v___x_2743_);
lean_ctor_set(v___x_2744_, 1, v___x_2742_);
return v___x_2744_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3(void){
_start:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; 
v___x_2745_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2746_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__2);
v___x_2747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2747_, 0, v___x_2746_);
lean_ctor_set(v___x_2747_, 1, v___x_2745_);
return v___x_2747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr(lean_object* v_e_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_){
_start:
{
lean_object* v___x_2754_; lean_object* v___x_2755_; 
v___x_2754_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__0));
v___x_2755_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___closed__3);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2754_, v_e_2748_, v___x_2755_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr___boxed(lean_object* v_e_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_){
_start:
{
lean_object* v_res_2764_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr(v_e_2758_, v_a_2759_, v_a_2760_, v_a_2761_, v_a_2762_);
v_res_2764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2764_, 0, _res.v0);
}
lean_dec(v_a_2762_);
lean_dec_ref(v_a_2761_);
lean_dec(v_a_2760_);
lean_dec_ref(v_a_2759_);
return v_res_2764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg(lean_object* v_ev_2768_, lean_object* v_e_2769_, lean_object* v_a_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_){
_start:
{
lean_object* v___x_2775_; uint8_t v___x_2776_; 
v___x_2775_ = l_Lean_Expr_cleanupAnnotations(v_e_2769_);
v___x_2776_ = l_Lean_Expr_isApp(v___x_2775_);
if (v___x_2776_ == 0)
{
lean_dec_ref(v___x_2775_);
lean_dec_ref(v_ev_2768_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v___x_2779_; lean_object* v___x_2780_; uint8_t v___x_2781_; 
v___x_2779_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2775_);
v___x_2780_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__8));
v___x_2781_ = l_Lean_Expr_isConstOf(v___x_2779_, v___x_2780_);
if (v___x_2781_ == 0)
{
uint8_t v___x_2782_; 
v___x_2782_ = l_Lean_Expr_isApp(v___x_2779_);
if (v___x_2782_ == 0)
{
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v_ev_2768_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v___x_2785_; lean_object* v___x_2786_; uint8_t v___x_2787_; 
v___x_2785_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2779_);
lean_dec_ref(v___x_2779_);
v___x_2786_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___closed__0));
v___x_2787_ = l_Lean_Expr_isConstOf(v___x_2785_, v___x_2786_);
lean_dec_ref(v___x_2785_);
if (v___x_2787_ == 0)
{
lean_dec_ref(v___x_2775_);
lean_dec_ref(v_ev_2768_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v_arg_2790_; lean_object* v___x_2791_; 
v_arg_2790_ = lean_ctor_get(v___x_2775_, 1);
lean_inc_ref(v_arg_2790_);
lean_dec_ref(v___x_2775_);
lean_inc(v_a_2773_);
lean_inc_ref(v_a_2772_);
lean_inc(v_a_2771_);
lean_inc_ref(v_a_2770_);
v___x_2791_ = lean_apply_6(v_ev_2768_, v_arg_2790_, v_a_2770_, v_a_2771_, v_a_2772_, v_a_2773_, lean_box(0));
if (lean_ptr_tag(v___x_2791_) == 0)
{
lean_object* v_a_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2800_; 
v_a_2792_ = lean_ctor_get(v___x_2791_, 0);
v_isSharedCheck_2800_ = !lean_is_exclusive(v___x_2791_);
if (v_isSharedCheck_2800_ == 0)
{
v___x_2794_ = v___x_2791_;
v_isShared_2795_ = v_isSharedCheck_2800_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_a_2792_);
lean_dec(v___x_2791_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2800_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v___x_2797_; 
if (v_isShared_2795_ == 0)
{
lean_ctor_set_tag(v___x_2794_, 1);
v___x_2797_ = v___x_2794_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2799_; 
v_reuseFailAlloc_2799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2799_, 0, v_a_2792_);
v___x_2797_ = v_reuseFailAlloc_2799_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
uint8_t v_tag_2798_; 
v_tag_2798_ = 0;
struct lean_results_1 _res = {v___x_2797_, v_tag_2798_};
return _res;
}
}
}
else
{
lean_object* v_a_2801_; uint8_t v_tag_2802_; 
v_a_2801_ = lean_ctor_get(v___x_2791_, 0);
lean_inc(v_a_2801_);
lean_dec_ref_known(v___x_2791_, 1);
v_tag_2802_ = 1;
struct lean_results_1 _res = {v_a_2801_, v_tag_2802_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2803_; uint8_t v_tag_2804_; 
lean_dec_ref(v___x_2779_);
lean_dec_ref(v___x_2775_);
lean_dec_ref(v_ev_2768_);
v___x_2803_ = lean_box(0);
v_tag_2804_ = 0;
struct lean_results_1 _res = {v___x_2803_, v_tag_2804_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg___boxed(lean_object* v_ev_2805_, lean_object* v_e_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_){
_start:
{
lean_object* v_res_2812_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg(v_ev_2805_, v_e_2806_, v_a_2807_, v_a_2808_, v_a_2809_, v_a_2810_);
v_res_2812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2812_, 0, _res.v0);
}
lean_dec(v_a_2810_);
lean_dec_ref(v_a_2809_);
lean_dec(v_a_2808_);
lean_dec_ref(v_a_2807_);
lean_dec_ref(v_e_2806_);
return v_res_2812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore(lean_object* v_00_u03b1_2813_, lean_object* v_ev_2814_, lean_object* v_e_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___redArg(v_ev_2814_, v_e_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___boxed(lean_object* v_00_u03b1_2823_, lean_object* v_ev_2824_, lean_object* v_e_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_){
_start:
{
lean_object* v_res_2831_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore(v_00_u03b1_2823_, v_ev_2824_, v_e_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_);
v_res_2831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2831_, 0, _res.v0);
}
lean_dec(v_a_2829_);
lean_dec_ref(v_a_2828_);
lean_dec(v_a_2827_);
lean_dec_ref(v_a_2826_);
lean_dec_ref(v_e_2825_);
return v_res_2831_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0(void){
_start:
{
uint8_t v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; 
v___x_2832_ = 0;
v___x_2833_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__1));
v___x_2834_ = l_Lean_MessageData_ofConstName(v___x_2833_, v___x_2832_);
return v___x_2834_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1(void){
_start:
{
lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; 
v___x_2835_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0, &l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__0);
v___x_2836_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2837_, 0, v___x_2836_);
lean_ctor_set(v___x_2837_, 1, v___x_2835_);
return v___x_2837_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2(void){
_start:
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; 
v___x_2838_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2839_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__1);
v___x_2840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2839_);
lean_ctor_set(v___x_2840_, 1, v___x_2838_);
return v___x_2840_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg(lean_object* v_ev_2841_, lean_object* v_e_2842_, lean_object* v_a_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_){
_start:
{
lean_object* v___x_2848_; lean_object* v___x_2849_; lean_object* v___y_2850_; uint8_t v___y_2851_; 
lean_inc_ref(v_ev_2841_);
v___x_2848_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExprCore___boxed), 8, 2);
lean_closure_set(v___x_2848_, 0, lean_box(0));
lean_closure_set(v___x_2848_, 1, v_ev_2841_);
v___x_2849_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2844_, v_a_2846_);
v___y_2850_ = _res.v0;
v___y_2851_ = _res.v1;
}
if (v___y_2851_ == 0)
{
lean_object* v___y_2852_; uint8_t v___y_2853_; 
lean_inc_ref(v_e_2842_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_2848_, v_e_2842_, v___x_2849_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_);
v___y_2852_ = _res.v0;
v___y_2853_ = _res.v1;
}
if (v___y_2853_ == 0)
{
lean_dec(v___y_2850_);
lean_dec_ref(v_e_2842_);
lean_dec_ref(v_ev_2841_);
struct lean_results_1 _res = {v___y_2852_, v___y_2853_};
return _res;
}
else
{
uint8_t v___x_2854_; 
v___x_2854_ = l_Lean_Exception_isInterrupt(v___y_2852_);
if (v___x_2854_ == 0)
{
uint8_t v___x_2855_; 
lean_inc(v___y_2852_);
v___x_2855_ = l_Lean_Exception_isRuntime(v___y_2852_);
if (v___x_2855_ == 0)
{
lean_object* v___y_2856_; uint8_t v___y_2857_; 
lean_dec(v___y_2852_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2850_, v_a_2844_, v_a_2846_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
if (v___y_2857_ == 0)
{
lean_object* v___x_2858_; 
lean_dec(v___y_2856_);
lean_inc(v_a_2846_);
lean_inc_ref(v_a_2845_);
lean_inc(v_a_2844_);
lean_inc_ref(v_a_2843_);
v___x_2858_ = lean_apply_6(v_ev_2841_, v_e_2842_, v_a_2843_, v_a_2844_, v_a_2845_, v_a_2846_, lean_box(0));
if (lean_ptr_tag(v___x_2858_) == 0)
{
lean_object* v_a_2859_; lean_object* v___x_2861_; uint8_t v_isShared_2862_; uint8_t v_isSharedCheck_2867_; 
v_a_2859_ = lean_ctor_get(v___x_2858_, 0);
v_isSharedCheck_2867_ = !lean_is_exclusive(v___x_2858_);
if (v_isSharedCheck_2867_ == 0)
{
v___x_2861_ = v___x_2858_;
v_isShared_2862_ = v_isSharedCheck_2867_;
goto v_resetjp_2860_;
}
else
{
lean_inc(v_a_2859_);
lean_dec(v___x_2858_);
v___x_2861_ = lean_box(0);
v_isShared_2862_ = v_isSharedCheck_2867_;
goto v_resetjp_2860_;
}
v_resetjp_2860_:
{
lean_object* v___x_2864_; 
if (v_isShared_2862_ == 0)
{
lean_ctor_set_tag(v___x_2861_, 1);
v___x_2864_ = v___x_2861_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2866_; 
v_reuseFailAlloc_2866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2866_, 0, v_a_2859_);
v___x_2864_ = v_reuseFailAlloc_2866_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
uint8_t v_tag_2865_; 
v_tag_2865_ = 0;
struct lean_results_1 _res = {v___x_2864_, v_tag_2865_};
return _res;
}
}
}
else
{
lean_object* v_a_2868_; uint8_t v_tag_2869_; 
v_a_2868_ = lean_ctor_get(v___x_2858_, 0);
lean_inc(v_a_2868_);
lean_dec_ref_known(v___x_2858_, 1);
v_tag_2869_ = 1;
struct lean_results_1 _res = {v_a_2868_, v_tag_2869_};
return _res;
}
}
else
{
uint8_t v_tag_2870_; 
lean_dec_ref(v_e_2842_);
lean_dec_ref(v_ev_2841_);
v_tag_2870_ = 1;
struct lean_results_1 _res = {v___y_2856_, v_tag_2870_};
return _res;
}
}
else
{
lean_dec(v___y_2850_);
lean_dec_ref(v_e_2842_);
lean_dec_ref(v_ev_2841_);
struct lean_results_1 _res = {v___y_2852_, v___y_2853_};
return _res;
}
}
else
{
lean_dec(v___y_2850_);
lean_dec_ref(v_e_2842_);
lean_dec_ref(v_ev_2841_);
struct lean_results_1 _res = {v___y_2852_, v___y_2853_};
return _res;
}
}
}
else
{
uint8_t v_tag_2871_; 
lean_dec_ref(v___x_2848_);
lean_dec_ref(v_e_2842_);
lean_dec_ref(v_ev_2841_);
v_tag_2871_ = 1;
struct lean_results_1 _res = {v___y_2850_, v_tag_2871_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg___boxed(lean_object* v_ev_2872_, lean_object* v_e_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_){
_start:
{
lean_object* v_res_2879_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg(v_ev_2872_, v_e_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
v_res_2879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2879_, 0, _res.v0);
}
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
lean_dec(v_a_2875_);
lean_dec_ref(v_a_2874_);
return v_res_2879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr(lean_object* v_00_u03b1_2880_, lean_object* v_ev_2881_, lean_object* v_e_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___redArg(v_ev_2881_, v_e_2882_, v_a_2883_, v_a_2884_, v_a_2885_, v_a_2886_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___boxed(lean_object* v_00_u03b1_2890_, lean_object* v_ev_2891_, lean_object* v_e_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_){
_start:
{
lean_object* v_res_2898_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr(v_00_u03b1_2890_, v_ev_2891_, v_e_2892_, v_a_2893_, v_a_2894_, v_a_2895_, v_a_2896_);
v_res_2898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2898_, 0, _res.v0);
}
lean_dec(v_a_2896_);
lean_dec_ref(v_a_2895_);
lean_dec(v_a_2894_);
lean_dec_ref(v_a_2893_);
return v_res_2898_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1(void){
_start:
{
lean_object* v___x_2900_; lean_object* v___x_2901_; 
v___x_2900_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__0));
v___x_2901_ = l_Lean_stringToMessageData(v___x_2900_);
return v___x_2901_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2(void){
_start:
{
uint8_t v___x_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; 
v___x_2902_ = 0;
v___x_2903_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__0));
v___x_2904_ = l_Lean_MessageData_ofConstName(v___x_2903_, v___x_2902_);
return v___x_2904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(lean_object* v_ev_2905_, lean_object* v_e_2906_, uint8_t v_didWHNF_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_){
_start:
{
lean_object* v___y_2914_; lean_object* v___y_2915_; lean_object* v___y_2916_; lean_object* v___y_2917_; lean_object* v___x_2936_; uint8_t v___x_2937_; 
v___x_2936_ = l_Lean_Expr_cleanupAnnotations(v_e_2906_);
v___x_2937_ = l_Lean_Expr_isApp(v___x_2936_);
if (v___x_2937_ == 0)
{
lean_dec_ref(v___x_2936_);
v___y_2914_ = v_a_2908_;
v___y_2915_ = v_a_2909_;
v___y_2916_ = v_a_2910_;
v___y_2917_ = v_a_2911_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2938_; lean_object* v___x_2939_; uint8_t v___x_2940_; 
v___x_2938_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2936_);
v___x_2939_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__5));
v___x_2940_ = l_Lean_Expr_isConstOf(v___x_2938_, v___x_2939_);
if (v___x_2940_ == 0)
{
uint8_t v___x_2941_; 
v___x_2941_ = l_Lean_Expr_isApp(v___x_2938_);
if (v___x_2941_ == 0)
{
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2936_);
v___y_2914_ = v_a_2908_;
v___y_2915_ = v_a_2909_;
v___y_2916_ = v_a_2910_;
v___y_2917_ = v_a_2911_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2942_; uint8_t v___x_2943_; 
v___x_2942_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2938_);
v___x_2943_ = l_Lean_Expr_isApp(v___x_2942_);
if (v___x_2943_ == 0)
{
lean_dec_ref(v___x_2942_);
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2936_);
v___y_2914_ = v_a_2908_;
v___y_2915_ = v_a_2909_;
v___y_2916_ = v_a_2910_;
v___y_2917_ = v_a_2911_;
goto v___jp_2913_;
}
else
{
lean_object* v___x_2944_; lean_object* v___x_2945_; uint8_t v___x_2946_; 
v___x_2944_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2942_);
lean_dec_ref(v___x_2942_);
v___x_2945_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00Lean_Elab_ConfigEval_EvalTerm_evalListStx_spec__2___closed__2));
v___x_2946_ = l_Lean_Expr_isConstOf(v___x_2944_, v___x_2945_);
lean_dec_ref(v___x_2944_);
if (v___x_2946_ == 0)
{
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2936_);
v___y_2914_ = v_a_2908_;
v___y_2915_ = v_a_2909_;
v___y_2916_ = v_a_2910_;
v___y_2917_ = v_a_2911_;
goto v___jp_2913_;
}
else
{
lean_object* v_arg_2947_; lean_object* v_arg_2948_; lean_object* v___x_2949_; 
lean_dec_ref(v_e_2906_);
v_arg_2947_ = lean_ctor_get(v___x_2936_, 1);
lean_inc_ref(v_arg_2947_);
lean_dec_ref(v___x_2936_);
v_arg_2948_ = lean_ctor_get(v___x_2938_, 1);
lean_inc_ref(v_arg_2948_);
lean_dec_ref(v___x_2938_);
lean_inc_ref(v_ev_2905_);
lean_inc(v_a_2911_);
lean_inc_ref(v_a_2910_);
lean_inc(v_a_2909_);
lean_inc_ref(v_a_2908_);
v___x_2949_ = lean_apply_6(v_ev_2905_, v_arg_2948_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, lean_box(0));
if (lean_ptr_tag(v___x_2949_) == 0)
{
lean_object* v_a_2950_; lean_object* v___y_2951_; uint8_t v___y_2952_; 
v_a_2950_ = lean_ctor_get(v___x_2949_, 0);
lean_inc(v_a_2950_);
lean_dec_ref_known(v___x_2949_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(v_ev_2905_, v_arg_2947_, v___x_2940_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_);
v___y_2951_ = _res.v0;
v___y_2952_ = _res.v1;
}
if (v___y_2952_ == 0)
{
lean_object* v___x_2953_; uint8_t v_tag_2954_; 
v___x_2953_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2953_, 0, v_a_2950_);
lean_ctor_set(v___x_2953_, 1, v___y_2951_);
v_tag_2954_ = 0;
struct lean_results_1 _res = {v___x_2953_, v_tag_2954_};
return _res;
}
else
{
lean_dec(v_a_2950_);
struct lean_results_1 _res = {v___y_2951_, v___y_2952_};
return _res;
}
}
else
{
lean_object* v_a_2955_; uint8_t v_tag_2956_; 
lean_dec_ref(v_arg_2947_);
lean_dec_ref(v_ev_2905_);
v_a_2955_ = lean_ctor_get(v___x_2949_, 0);
lean_inc(v_a_2955_);
lean_dec_ref_known(v___x_2949_, 1);
v_tag_2956_ = 1;
struct lean_results_1 _res = {v_a_2955_, v_tag_2956_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_2957_; uint8_t v_tag_2958_; 
lean_dec_ref(v___x_2938_);
lean_dec_ref(v___x_2936_);
lean_dec_ref(v_e_2906_);
lean_dec_ref(v_ev_2905_);
v___x_2957_ = lean_box(0);
v_tag_2958_ = 0;
struct lean_results_1 _res = {v___x_2957_, v_tag_2958_};
return _res;
}
}
v___jp_2913_:
{
if (v_didWHNF_2907_ == 0)
{
uint8_t v___x_2918_; lean_object* v___x_2919_; 
v___x_2918_ = 1;
v___x_2919_ = lean_whnf(v_e_2906_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
if (lean_ptr_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2920_);
lean_dec_ref_known(v___x_2919_, 1);
v_e_2906_ = v_a_2920_;
v_didWHNF_2907_ = v___x_2918_;
v_a_2908_ = v___y_2914_;
v_a_2909_ = v___y_2915_;
v_a_2910_ = v___y_2916_;
v_a_2911_ = v___y_2917_;
goto _start;
}
else
{
lean_object* v_a_2923_; uint8_t v_tag_2924_; 
lean_dec_ref(v_ev_2905_);
v_a_2923_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2923_);
lean_dec_ref_known(v___x_2919_, 1);
v_tag_2924_ = 1;
struct lean_results_1 _res = {v_a_2923_, v_tag_2924_};
return _res;
}
}
else
{
lean_object* v___x_2925_; lean_object* v___x_2926_; lean_object* v___x_2927_; lean_object* v___x_2928_; lean_object* v___x_2929_; lean_object* v___x_2930_; lean_object* v___x_2931_; lean_object* v___x_2932_; lean_object* v___x_2933_; 
lean_dec_ref(v_ev_2905_);
v___x_2925_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__1);
v___x_2926_ = l_Lean_indentExpr(v_e_2906_);
v___x_2927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2927_, 0, v___x_2925_);
lean_ctor_set(v___x_2927_, 1, v___x_2926_);
v___x_2928_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_2929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2927_);
lean_ctor_set(v___x_2929_, 1, v___x_2928_);
v___x_2930_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___closed__2);
v___x_2931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2931_, 0, v___x_2929_);
lean_ctor_set(v___x_2931_, 1, v___x_2930_);
v___x_2932_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_2933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2933_, 0, v___x_2931_);
lean_ctor_set(v___x_2933_, 1, v___x_2932_);
return l_Lean_throwError___at___00Option_getM___at___00Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore_spec__0_spec__0___redArg(v___x_2933_, v___y_2914_, v___y_2915_, v___y_2916_, v___y_2917_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg___boxed(lean_object* v_ev_2959_, lean_object* v_e_2960_, lean_object* v_didWHNF_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_){
_start:
{
uint8_t v_didWHNF_boxed_2967_; lean_object* v_res_2968_; 
v_didWHNF_boxed_2967_ = lean_unbox(v_didWHNF_2961_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(v_ev_2959_, v_e_2960_, v_didWHNF_boxed_2967_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_);
v_res_2968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2968_, 0, _res.v0);
}
lean_dec(v_a_2965_);
lean_dec_ref(v_a_2964_);
lean_dec(v_a_2963_);
lean_dec_ref(v_a_2962_);
return v_res_2968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr(lean_object* v_00_u03b1_2969_, lean_object* v_ev_2970_, lean_object* v_e_2971_, uint8_t v_didWHNF_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_, lean_object* v_a_2975_, lean_object* v_a_2976_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(v_ev_2970_, v_e_2971_, v_didWHNF_2972_, v_a_2973_, v_a_2974_, v_a_2975_, v_a_2976_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___boxed(lean_object* v_00_u03b1_2980_, lean_object* v_ev_2981_, lean_object* v_e_2982_, lean_object* v_didWHNF_2983_, lean_object* v_a_2984_, lean_object* v_a_2985_, lean_object* v_a_2986_, lean_object* v_a_2987_, lean_object* v_a_2988_){
_start:
{
uint8_t v_didWHNF_boxed_2989_; lean_object* v_res_2990_; 
v_didWHNF_boxed_2989_ = lean_unbox(v_didWHNF_2983_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr(v_00_u03b1_2980_, v_ev_2981_, v_e_2982_, v_didWHNF_boxed_2989_, v_a_2984_, v_a_2985_, v_a_2986_, v_a_2987_);
v_res_2990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2990_, 0, _res.v0);
}
lean_dec(v_a_2987_);
lean_dec_ref(v_a_2986_);
lean_dec(v_a_2985_);
lean_dec_ref(v_a_2984_);
return v_res_2990_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0(lean_object* v_ev_2997_, lean_object* v_e_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_){
_start:
{
lean_object* v___x_3004_; uint8_t v___x_3005_; 
v___x_3004_ = l_Lean_Expr_cleanupAnnotations(v_e_2998_);
v___x_3005_ = l_Lean_Expr_isApp(v___x_3004_);
if (v___x_3005_ == 0)
{
lean_dec_ref(v___x_3004_);
lean_dec_ref(v_ev_2997_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v___x_3008_; uint8_t v___x_3009_; 
v___x_3008_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3004_);
v___x_3009_ = l_Lean_Expr_isApp(v___x_3008_);
if (v___x_3009_ == 0)
{
lean_dec_ref(v___x_3008_);
lean_dec_ref(v___x_3004_);
lean_dec_ref(v_ev_2997_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
lean_object* v_arg_3012_; lean_object* v___y_3014_; lean_object* v___y_3015_; lean_object* v___y_3016_; lean_object* v___y_3017_; lean_object* v___x_3024_; lean_object* v___x_3025_; uint8_t v___x_3026_; 
v_arg_3012_ = lean_ctor_get(v___x_3004_, 1);
lean_inc_ref(v_arg_3012_);
lean_dec_ref(v___x_3004_);
v___x_3024_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3008_);
lean_dec_ref(v___x_3008_);
v___x_3025_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__0));
v___x_3026_ = l_Lean_Expr_isConstOf(v___x_3024_, v___x_3025_);
if (v___x_3026_ == 0)
{
lean_object* v___x_3027_; uint8_t v___x_3028_; 
v___x_3027_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___closed__1));
v___x_3028_ = l_Lean_Expr_isConstOf(v___x_3024_, v___x_3027_);
lean_dec_ref(v___x_3024_);
if (v___x_3028_ == 0)
{
lean_dec_ref(v_arg_3012_);
lean_dec_ref(v_ev_2997_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
v___y_3014_ = v___y_2999_;
v___y_3015_ = v___y_3000_;
v___y_3016_ = v___y_3001_;
v___y_3017_ = v___y_3002_;
goto v___jp_3013_;
}
}
else
{
lean_dec_ref(v___x_3024_);
v___y_3014_ = v___y_2999_;
v___y_3015_ = v___y_3000_;
v___y_3016_ = v___y_3001_;
v___y_3017_ = v___y_3002_;
goto v___jp_3013_;
}
v___jp_3013_:
{
uint8_t v___x_3018_; lean_object* v___y_3019_; uint8_t v___y_3020_; 
v___x_3018_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(v_ev_2997_, v_arg_3012_, v___x_3018_, v___y_3014_, v___y_3015_, v___y_3016_, v___y_3017_);
v___y_3019_ = _res.v0;
v___y_3020_ = _res.v1;
}
if (v___y_3020_ == 0)
{
lean_object* v___x_3021_; uint8_t v_tag_3022_; 
v___x_3021_ = lean_array_mk(v___y_3019_);
v_tag_3022_ = 0;
struct lean_results_1 _res = {v___x_3021_, v_tag_3022_};
return _res;
}
else
{
uint8_t v_tag_3023_; 
v_tag_3023_ = 1;
struct lean_results_1 _res = {v___y_3019_, v_tag_3023_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___boxed(lean_object* v_ev_3031_, lean_object* v_e_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
lean_object* v_res_3038_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0(v_ev_3031_, v_e_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_);
v_res_3038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3038_, 0, _res.v0);
}
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
lean_dec(v___y_3034_);
lean_dec_ref(v___y_3033_);
lean_dec_ref(v_e_3032_);
return v_res_3038_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0(void){
_start:
{
uint8_t v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v___x_3039_ = 0;
v___x_3040_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__1));
v___x_3041_ = l_Lean_MessageData_ofConstName(v___x_3040_, v___x_3039_);
return v___x_3041_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1(void){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; 
v___x_3042_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0, &l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__0);
v___x_3043_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_3044_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3044_, 0, v___x_3043_);
lean_ctor_set(v___x_3044_, 1, v___x_3042_);
return v___x_3044_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2(void){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; 
v___x_3045_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_3046_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__1);
v___x_3047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3047_, 0, v___x_3046_);
lean_ctor_set(v___x_3047_, 1, v___x_3045_);
return v___x_3047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg(lean_object* v_ev_3048_, lean_object* v_e_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_){
_start:
{
lean_object* v___f_3055_; lean_object* v___x_3056_; 
v___f_3055_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3055_, 0, v_ev_3048_);
v___x_3056_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___closed__2);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___f_3055_, v_e_3049_, v___x_3056_, v_a_3050_, v_a_3051_, v_a_3052_, v_a_3053_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg___boxed(lean_object* v_ev_3059_, lean_object* v_e_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
lean_object* v_res_3066_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg(v_ev_3059_, v_e_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_);
v_res_3066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3066_, 0, _res.v0);
}
lean_dec(v_a_3064_);
lean_dec_ref(v_a_3063_);
lean_dec(v_a_3062_);
lean_dec_ref(v_a_3061_);
return v_res_3066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr(lean_object* v_00_u03b1_3067_, lean_object* v_ev_3068_, lean_object* v_e_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_, lean_object* v_a_3072_, lean_object* v_a_3073_){
_start:
{
return l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___redArg(v_ev_3068_, v_e_3069_, v_a_3070_, v_a_3071_, v_a_3072_, v_a_3073_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___boxed(lean_object* v_00_u03b1_3077_, lean_object* v_ev_3078_, lean_object* v_e_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr(v_00_u03b1_3077_, v_ev_3078_, v_e_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
v_res_3085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3085_, 0, _res.v0);
}
lean_dec(v_a_3083_);
lean_dec_ref(v_a_3082_);
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
return v_res_3085_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore(lean_object* v_e_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_){
_start:
{
lean_object* v___y_3093_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v___x_3165_; uint8_t v___x_3166_; 
v___x_3165_ = l_Lean_Expr_cleanupAnnotations(v_e_3086_);
v___x_3166_ = l_Lean_Expr_isApp(v___x_3165_);
if (v___x_3166_ == 0)
{
lean_dec_ref(v___x_3165_);
v___y_3093_ = v_a_3087_;
v___y_3094_ = v_a_3088_;
v___y_3095_ = v_a_3089_;
v___y_3096_ = v_a_3090_;
goto v___jp_3092_;
}
else
{
lean_object* v_arg_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; uint8_t v___x_3170_; 
v_arg_3167_ = lean_ctor_get(v___x_3165_, 1);
lean_inc_ref(v_arg_3167_);
v___x_3168_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3165_);
lean_dec_ref(v___x_3165_);
v___x_3169_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__15));
v___x_3170_ = l_Lean_Expr_isConstOf(v___x_3168_, v___x_3169_);
if (v___x_3170_ == 0)
{
lean_object* v___x_3171_; uint8_t v___x_3172_; 
v___x_3171_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__13));
v___x_3172_ = l_Lean_Expr_isConstOf(v___x_3168_, v___x_3171_);
if (v___x_3172_ == 0)
{
lean_object* v___x_3173_; uint8_t v___x_3174_; 
v___x_3173_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__11));
v___x_3174_ = l_Lean_Expr_isConstOf(v___x_3168_, v___x_3173_);
if (v___x_3174_ == 0)
{
lean_object* v___x_3175_; uint8_t v___x_3176_; 
v___x_3175_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__9));
v___x_3176_ = l_Lean_Expr_isConstOf(v___x_3168_, v___x_3175_);
if (v___x_3176_ == 0)
{
lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3177_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_evalDataValueStx___closed__7));
v___x_3178_ = l_Lean_Expr_isConstOf(v___x_3168_, v___x_3177_);
lean_dec_ref(v___x_3168_);
if (v___x_3178_ == 0)
{
lean_dec_ref(v_arg_3167_);
v___y_3093_ = v_a_3087_;
v___y_3094_ = v_a_3088_;
v___y_3095_ = v_a_3089_;
v___y_3096_ = v_a_3090_;
goto v___jp_3092_;
}
else
{
lean_object* v___y_3179_; uint8_t v___y_3180_; 
lean_dec_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr(v_arg_3167_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
v___y_3179_ = _res.v0;
v___y_3180_ = _res.v1;
}
if (v___y_3180_ == 0)
{
lean_object* v___x_3181_; uint8_t v___x_3182_; uint8_t v_tag_3183_; 
v___x_3181_ = lean_alloc_ctor(1, 0, 1);
v___x_3182_ = lean_unbox(v___y_3179_);
lean_dec(v___y_3179_);
lean_ctor_set_uint8(v___x_3181_, 0, v___x_3182_);
v_tag_3183_ = 0;
struct lean_results_1 _res = {v___x_3181_, v_tag_3183_};
return _res;
}
else
{
uint8_t v_tag_3184_; 
v_tag_3184_ = 1;
struct lean_results_1 _res = {v___y_3179_, v_tag_3184_};
return _res;
}
}
}
else
{
lean_object* v___y_3185_; uint8_t v___y_3186_; 
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExpr(v_arg_3167_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
v___y_3185_ = _res.v0;
v___y_3186_ = _res.v1;
}
if (v___y_3186_ == 0)
{
lean_object* v___x_3187_; uint8_t v_tag_3188_; 
v___x_3187_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3187_, 0, v___y_3185_);
v_tag_3188_ = 0;
struct lean_results_1 _res = {v___x_3187_, v_tag_3188_};
return _res;
}
else
{
uint8_t v_tag_3189_; 
v_tag_3189_ = 1;
struct lean_results_1 _res = {v___y_3185_, v_tag_3189_};
return _res;
}
}
}
else
{
lean_object* v___y_3190_; uint8_t v___y_3191_; 
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalIntExpr(v_arg_3167_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
v___y_3190_ = _res.v0;
v___y_3191_ = _res.v1;
}
if (v___y_3191_ == 0)
{
lean_object* v___x_3192_; uint8_t v_tag_3193_; 
v___x_3192_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3192_, 0, v___y_3190_);
v_tag_3193_ = 0;
struct lean_results_1 _res = {v___x_3192_, v_tag_3193_};
return _res;
}
else
{
uint8_t v_tag_3194_; 
v_tag_3194_ = 1;
struct lean_results_1 _res = {v___y_3190_, v_tag_3194_};
return _res;
}
}
}
else
{
lean_object* v___y_3195_; uint8_t v___y_3196_; 
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalStringExpr(v_arg_3167_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
if (v___y_3196_ == 0)
{
lean_object* v___x_3197_; uint8_t v_tag_3198_; 
v___x_3197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3197_, 0, v___y_3195_);
v_tag_3198_ = 0;
struct lean_results_1 _res = {v___x_3197_, v_tag_3198_};
return _res;
}
else
{
uint8_t v_tag_3199_; 
v_tag_3199_ = 1;
struct lean_results_1 _res = {v___y_3195_, v_tag_3199_};
return _res;
}
}
}
else
{
lean_object* v___y_3200_; uint8_t v___y_3201_; 
lean_dec_ref(v___x_3168_);
lean_dec_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNameExpr(v_arg_3167_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_);
v___y_3200_ = _res.v0;
v___y_3201_ = _res.v1;
}
if (v___y_3201_ == 0)
{
lean_object* v___x_3202_; uint8_t v_tag_3203_; 
v___x_3202_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3202_, 0, v___y_3200_);
v_tag_3203_ = 0;
struct lean_results_1 _res = {v___x_3202_, v_tag_3203_};
return _res;
}
else
{
uint8_t v_tag_3204_; 
v_tag_3204_ = 1;
struct lean_results_1 _res = {v___y_3200_, v_tag_3204_};
return _res;
}
}
}
v___jp_3092_:
{
lean_object* v___y_3097_; uint8_t v___y_3098_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3094_, v___y_3096_);
v___y_3097_ = _res.v0;
v___y_3098_ = _res.v1;
}
if (v___y_3098_ == 0)
{
lean_object* v___y_3099_; uint8_t v___y_3100_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore(v_e_3086_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_);
v___y_3099_ = _res.v0;
v___y_3100_ = _res.v1;
}
if (v___y_3100_ == 0)
{
lean_object* v___x_3101_; uint8_t v___x_3102_; uint8_t v_tag_3103_; 
lean_dec(v___y_3097_);
lean_dec_ref(v_e_3086_);
v___x_3101_ = lean_alloc_ctor(1, 0, 1);
v___x_3102_ = lean_unbox(v___y_3099_);
lean_dec(v___y_3099_);
lean_ctor_set_uint8(v___x_3101_, 0, v___x_3102_);
v_tag_3103_ = 0;
struct lean_results_1 _res = {v___x_3101_, v_tag_3103_};
return _res;
}
else
{
lean_object* v___x_3104_; uint8_t v___x_3105_; 
lean_inc(v___y_3099_);
v___x_3104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3104_, 0, v___y_3099_);
v___x_3105_ = l_Lean_Exception_isInterrupt(v___y_3099_);
if (v___x_3105_ == 0)
{
uint8_t v___x_3106_; 
v___x_3106_ = l_Lean_Exception_isRuntime(v___y_3099_);
if (v___x_3106_ == 0)
{
lean_object* v___y_3107_; uint8_t v___y_3108_; 
lean_dec_ref_known(v___x_3104_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3097_, v___y_3094_, v___y_3096_);
v___y_3107_ = _res.v0;
v___y_3108_ = _res.v1;
}
if (v___y_3108_ == 0)
{
lean_object* v___y_3109_; uint8_t v___y_3110_; 
lean_dec(v___y_3107_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3094_, v___y_3096_);
v___y_3109_ = _res.v0;
v___y_3110_ = _res.v1;
}
if (v___y_3110_ == 0)
{
lean_object* v___y_3111_; uint8_t v___y_3112_; 
lean_inc_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNatExprCore___redArg(v_e_3086_);
v___y_3111_ = _res.v0;
v___y_3112_ = _res.v1;
}
if (v___y_3112_ == 0)
{
lean_object* v___x_3113_; uint8_t v_tag_3114_; 
lean_dec(v___y_3109_);
lean_dec_ref(v_e_3086_);
v___x_3113_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3113_, 0, v___y_3111_);
v_tag_3114_ = 0;
struct lean_results_1 _res = {v___x_3113_, v_tag_3114_};
return _res;
}
else
{
lean_object* v___x_3115_; uint8_t v___x_3116_; 
lean_inc(v___y_3111_);
v___x_3115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3115_, 0, v___y_3111_);
v___x_3116_ = l_Lean_Exception_isInterrupt(v___y_3111_);
if (v___x_3116_ == 0)
{
uint8_t v___x_3117_; 
v___x_3117_ = l_Lean_Exception_isRuntime(v___y_3111_);
if (v___x_3117_ == 0)
{
lean_object* v___y_3118_; uint8_t v___y_3119_; 
lean_dec_ref_known(v___x_3115_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3109_, v___y_3094_, v___y_3096_);
v___y_3118_ = _res.v0;
v___y_3119_ = _res.v1;
}
if (v___y_3119_ == 0)
{
lean_object* v___y_3120_; uint8_t v___y_3121_; 
lean_dec(v___y_3118_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3094_, v___y_3096_);
v___y_3120_ = _res.v0;
v___y_3121_ = _res.v1;
}
if (v___y_3121_ == 0)
{
lean_object* v___y_3122_; uint8_t v___y_3123_; 
lean_inc_ref(v_e_3086_);
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalIntExprCore(v_e_3086_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_);
v___y_3122_ = _res.v0;
v___y_3123_ = _res.v1;
}
if (v___y_3123_ == 0)
{
lean_object* v___x_3124_; uint8_t v_tag_3125_; 
lean_dec(v___y_3120_);
lean_dec_ref(v_e_3086_);
v___x_3124_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3124_, 0, v___y_3122_);
v_tag_3125_ = 0;
struct lean_results_1 _res = {v___x_3124_, v_tag_3125_};
return _res;
}
else
{
lean_object* v___x_3126_; uint8_t v___x_3127_; 
lean_inc(v___y_3122_);
v___x_3126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3126_, 0, v___y_3122_);
v___x_3127_ = l_Lean_Exception_isInterrupt(v___y_3122_);
if (v___x_3127_ == 0)
{
uint8_t v___x_3128_; 
v___x_3128_ = l_Lean_Exception_isRuntime(v___y_3122_);
if (v___x_3128_ == 0)
{
lean_object* v___y_3129_; uint8_t v___y_3130_; 
lean_dec_ref_known(v___x_3126_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3120_, v___y_3094_, v___y_3096_);
v___y_3129_ = _res.v0;
v___y_3130_ = _res.v1;
}
if (v___y_3130_ == 0)
{
lean_object* v___y_3131_; uint8_t v___y_3132_; 
lean_dec(v___y_3129_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3094_, v___y_3096_);
v___y_3131_ = _res.v0;
v___y_3132_ = _res.v1;
}
if (v___y_3132_ == 0)
{
lean_object* v___y_3133_; uint8_t v___y_3134_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalStringExprCore___redArg(v_e_3086_);
v___y_3133_ = _res.v0;
v___y_3134_ = _res.v1;
}
if (v___y_3134_ == 0)
{
lean_object* v___x_3135_; uint8_t v_tag_3136_; 
lean_dec(v___y_3131_);
lean_dec_ref(v_e_3086_);
v___x_3135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3135_, 0, v___y_3133_);
v_tag_3136_ = 0;
struct lean_results_1 _res = {v___x_3135_, v_tag_3136_};
return _res;
}
else
{
lean_object* v___x_3137_; uint8_t v___x_3138_; 
lean_inc(v___y_3133_);
v___x_3137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3137_, 0, v___y_3133_);
v___x_3138_ = l_Lean_Exception_isInterrupt(v___y_3133_);
if (v___x_3138_ == 0)
{
uint8_t v___x_3139_; 
v___x_3139_ = l_Lean_Exception_isRuntime(v___y_3133_);
if (v___x_3139_ == 0)
{
lean_object* v___y_3140_; uint8_t v___y_3141_; 
lean_dec_ref_known(v___x_3137_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3131_, v___y_3094_, v___y_3096_);
v___y_3140_ = _res.v0;
v___y_3141_ = _res.v1;
}
if (v___y_3141_ == 0)
{
lean_object* v___y_3142_; uint8_t v___y_3143_; 
lean_dec(v___y_3140_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_3094_, v___y_3096_);
v___y_3142_ = _res.v0;
v___y_3143_ = _res.v1;
}
if (v___y_3143_ == 0)
{
lean_object* v___y_3144_; uint8_t v___y_3145_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalNameExprCore___redArg(v_e_3086_);
v___y_3144_ = _res.v0;
v___y_3145_ = _res.v1;
}
if (v___y_3145_ == 0)
{
lean_object* v___x_3146_; uint8_t v_tag_3147_; 
lean_dec(v___y_3142_);
v___x_3146_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_3146_, 0, v___y_3144_);
v_tag_3147_ = 0;
struct lean_results_1 _res = {v___x_3146_, v_tag_3147_};
return _res;
}
else
{
lean_object* v___x_3148_; uint8_t v___x_3149_; 
lean_inc(v___y_3144_);
v___x_3148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3148_, 0, v___y_3144_);
v___x_3149_ = l_Lean_Exception_isInterrupt(v___y_3144_);
if (v___x_3149_ == 0)
{
uint8_t v___x_3150_; 
v___x_3150_ = l_Lean_Exception_isRuntime(v___y_3144_);
if (v___x_3150_ == 0)
{
lean_object* v___y_3151_; uint8_t v___y_3152_; 
lean_dec_ref_known(v___x_3148_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_3142_, v___y_3094_, v___y_3096_);
v___y_3151_ = _res.v0;
v___y_3152_ = _res.v1;
}
if (v___y_3152_ == 0)
{
lean_dec(v___y_3151_);
return l_Lean_Elab_ConfigEval_throwUnsupportedExpr___at___00Lean_Elab_ConfigEval_EvalExpr_evalBoolExprCore_spec__0___redArg();
}
else
{
uint8_t v_tag_3155_; 
v_tag_3155_ = 1;
struct lean_results_1 _res = {v___y_3151_, v_tag_3155_};
return _res;
}
}
else
{
lean_dec(v___y_3142_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3148_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3148_);
lean_dec_ref(v___x_3148_);
return _res;
}
}
else
{
lean_dec(v___y_3144_);
lean_dec(v___y_3142_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3148_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3148_);
lean_dec_ref(v___x_3148_);
return _res;
}
}
}
else
{
uint8_t v_tag_3156_; 
lean_dec_ref(v_e_3086_);
v_tag_3156_ = 1;
struct lean_results_1 _res = {v___y_3142_, v_tag_3156_};
return _res;
}
}
else
{
uint8_t v_tag_3157_; 
lean_dec_ref(v_e_3086_);
v_tag_3157_ = 1;
struct lean_results_1 _res = {v___y_3140_, v_tag_3157_};
return _res;
}
}
else
{
lean_dec(v___y_3131_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3137_);
lean_dec_ref(v___x_3137_);
return _res;
}
}
else
{
lean_dec(v___y_3133_);
lean_dec(v___y_3131_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3137_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3137_);
lean_dec_ref(v___x_3137_);
return _res;
}
}
}
else
{
uint8_t v_tag_3158_; 
lean_dec_ref(v_e_3086_);
v_tag_3158_ = 1;
struct lean_results_1 _res = {v___y_3131_, v_tag_3158_};
return _res;
}
}
else
{
uint8_t v_tag_3159_; 
lean_dec_ref(v_e_3086_);
v_tag_3159_ = 1;
struct lean_results_1 _res = {v___y_3129_, v_tag_3159_};
return _res;
}
}
else
{
lean_dec(v___y_3120_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3126_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3126_);
lean_dec_ref(v___x_3126_);
return _res;
}
}
else
{
lean_dec(v___y_3122_);
lean_dec(v___y_3120_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3126_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3126_);
lean_dec_ref(v___x_3126_);
return _res;
}
}
}
else
{
uint8_t v_tag_3160_; 
lean_dec_ref(v_e_3086_);
v_tag_3160_ = 1;
struct lean_results_1 _res = {v___y_3120_, v_tag_3160_};
return _res;
}
}
else
{
uint8_t v_tag_3161_; 
lean_dec_ref(v_e_3086_);
v_tag_3161_ = 1;
struct lean_results_1 _res = {v___y_3118_, v_tag_3161_};
return _res;
}
}
else
{
lean_dec(v___y_3109_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3115_);
lean_dec_ref(v___x_3115_);
return _res;
}
}
else
{
lean_dec(v___y_3111_);
lean_dec(v___y_3109_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3115_);
lean_dec_ref(v___x_3115_);
return _res;
}
}
}
else
{
uint8_t v_tag_3162_; 
lean_dec_ref(v_e_3086_);
v_tag_3162_ = 1;
struct lean_results_1 _res = {v___y_3109_, v_tag_3162_};
return _res;
}
}
else
{
uint8_t v_tag_3163_; 
lean_dec_ref(v_e_3086_);
v_tag_3163_ = 1;
struct lean_results_1 _res = {v___y_3107_, v_tag_3163_};
return _res;
}
}
else
{
lean_dec(v___y_3097_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3104_);
lean_dec_ref(v___x_3104_);
return _res;
}
}
else
{
lean_dec(v___y_3099_);
lean_dec(v___y_3097_);
lean_dec_ref(v_e_3086_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3104_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3104_);
lean_dec_ref(v___x_3104_);
return _res;
}
}
}
else
{
uint8_t v_tag_3164_; 
lean_dec_ref(v_e_3086_);
v_tag_3164_ = 1;
struct lean_results_1 _res = {v___y_3097_, v_tag_3164_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore___boxed(lean_object* v_e_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_){
_start:
{
lean_object* v_res_3211_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExprCore(v_e_3205_, v_a_3206_, v_a_3207_, v_a_3208_, v_a_3209_);
v_res_3211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3211_, 0, _res.v0);
}
lean_dec(v_a_3209_);
lean_dec_ref(v_a_3208_);
lean_dec(v_a_3207_);
lean_dec_ref(v_a_3206_);
return v_res_3211_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1(void){
_start:
{
uint8_t v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3213_ = 0;
v___x_3214_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalTerm_instDataValue___closed__1));
v___x_3215_ = l_Lean_MessageData_ofConstName(v___x_3214_, v___x_3213_);
return v___x_3215_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2(void){
_start:
{
lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3216_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__1);
v___x_3217_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__2);
v___x_3218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3218_, 0, v___x_3217_);
lean_ctor_set(v___x_3218_, 1, v___x_3216_);
return v___x_3218_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3(void){
_start:
{
lean_object* v___x_3219_; lean_object* v___x_3220_; lean_object* v___x_3221_; 
v___x_3219_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6, &l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalBoolExpr___closed__6);
v___x_3220_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2, &l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__2);
v___x_3221_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3221_, 0, v___x_3220_);
lean_ctor_set(v___x_3221_, 1, v___x_3219_);
return v___x_3221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr(lean_object* v_e_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_){
_start:
{
lean_object* v___x_3228_; lean_object* v___x_3229_; 
v___x_3228_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__0));
v___x_3229_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3, &l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___closed__3);
return l_Lean_Elab_ConfigEval_EvalExpr_withWHNF___redArg(v___x_3228_, v_e_3222_, v___x_3229_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr___boxed(lean_object* v_e_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_evalDataValueExpr(v_e_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_);
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
lean_dec(v_a_3236_);
lean_dec_ref(v_a_3235_);
lean_dec(v_a_3234_);
lean_dec_ref(v_a_3233_);
return v_res_3238_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1(void){
_start:
{
lean_object* v___x_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v___x_3240_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalBoolStx___closed__3);
v___x_3241_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__0));
v___x_3242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3242_, 0, v___x_3241_);
lean_ctor_set(v___x_3242_, 1, v___x_3240_);
return v___x_3242_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instBool(void){
_start:
{
lean_object* v___x_3243_; 
v___x_3243_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_instBool___closed__1);
return v___x_3243_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1(void){
_start:
{
lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; 
v___x_3245_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNatStx___closed__3);
v___x_3246_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__0));
v___x_3247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3247_, 0, v___x_3246_);
lean_ctor_set(v___x_3247_, 1, v___x_3245_);
return v___x_3247_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instNat(void){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_instNat___closed__1);
return v___x_3248_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1(void){
_start:
{
lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; 
v___x_3250_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalIntStx___closed__3);
v___x_3251_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__0));
v___x_3252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3252_, 0, v___x_3251_);
lean_ctor_set(v___x_3252_, 1, v___x_3250_);
return v___x_3252_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instInt(void){
_start:
{
lean_object* v___x_3253_; 
v___x_3253_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_instInt___closed__1);
return v___x_3253_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1(void){
_start:
{
lean_object* v___x_3255_; lean_object* v___x_3256_; lean_object* v___x_3257_; 
v___x_3255_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalStringStx___closed__3);
v___x_3256_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__0));
v___x_3257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3257_, 0, v___x_3256_);
lean_ctor_set(v___x_3257_, 1, v___x_3255_);
return v___x_3257_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instString(void){
_start:
{
lean_object* v___x_3258_; 
v___x_3258_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_instString___closed__1);
return v___x_3258_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1(void){
_start:
{
lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___x_3262_; 
v___x_3260_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3, &l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalNameStx___closed__3);
v___x_3261_ = ((lean_object*)(l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__0));
v___x_3262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3262_, 0, v___x_3261_);
lean_ctor_set(v___x_3262_, 1, v___x_3260_);
return v___x_3262_;
}
}
static lean_object* _init_l_Lean_Elab_ConfigEval_EvalExpr_instName(void){
_start:
{
lean_object* v___x_3263_; 
v___x_3263_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1, &l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalExpr_instName___closed__1);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instOption___redArg(lean_object* v_inst_3264_){
_start:
{
lean_object* v_evalExpr_3265_; lean_object* v_expectedType_x3f_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3287_; 
v_evalExpr_3265_ = lean_ctor_get(v_inst_3264_, 0);
v_expectedType_x3f_3266_ = lean_ctor_get(v_inst_3264_, 1);
v_isSharedCheck_3287_ = !lean_is_exclusive(v_inst_3264_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3268_ = v_inst_3264_;
v_isShared_3269_ = v_isSharedCheck_3287_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_expectedType_x3f_3266_);
lean_inc(v_evalExpr_3265_);
lean_dec(v_inst_3264_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3287_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3270_; 
v___x_3270_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___boxed), 8, 2);
lean_closure_set(v___x_3270_, 0, lean_box(0));
lean_closure_set(v___x_3270_, 1, v_evalExpr_3265_);
if (!lean_is_scalar(v_expectedType_x3f_3266_))
{
lean_object* v_val_3274_; lean_object* v___x_3276_; uint8_t v_isShared_3277_; uint8_t v_isSharedCheck_3286_; 
v_val_3274_ = lean_ctor_get(v_expectedType_x3f_3266_, 0);
v_isSharedCheck_3286_ = !lean_is_exclusive(v_expectedType_x3f_3266_);
if (v_isSharedCheck_3286_ == 0)
{
v___x_3276_ = v_expectedType_x3f_3266_;
v_isShared_3277_ = v_isSharedCheck_3286_;
goto v_resetjp_3275_;
}
else
{
lean_inc(v_val_3274_);
lean_dec(v_expectedType_x3f_3266_);
v___x_3276_ = lean_box(0);
v_isShared_3277_ = v_isSharedCheck_3286_;
goto v_resetjp_3275_;
}
v_resetjp_3275_:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3281_; 
v___x_3278_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalOptionStx___redArg___closed__2);
v___x_3279_ = l_Lean_Expr_app___override(v___x_3278_, v_val_3274_);
if (v_isShared_3277_ == 0)
{
lean_ctor_set(v___x_3276_, 0, v___x_3279_);
v___x_3281_ = v___x_3276_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v___x_3279_);
v___x_3281_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
lean_object* v___x_3283_; 
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 1, v___x_3281_);
lean_ctor_set(v___x_3268_, 0, v___x_3270_);
v___x_3283_ = v___x_3268_;
goto v_reusejp_3282_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___x_3270_);
lean_ctor_set(v_reuseFailAlloc_3284_, 1, v___x_3281_);
v___x_3283_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3282_;
}
v_reusejp_3282_:
{
return v___x_3283_;
}
}
}
}
else
{
lean_object* v___x_3272_; 
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 0, v___x_3270_);
v___x_3272_ = v___x_3268_;
goto v_reusejp_3271_;
}
else
{
lean_object* v_reuseFailAlloc_3273_; 
v_reuseFailAlloc_3273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3273_, 0, v___x_3270_);
lean_ctor_set(v_reuseFailAlloc_3273_, 1, v_expectedType_x3f_3266_);
v___x_3272_ = v_reuseFailAlloc_3273_;
goto v_reusejp_3271_;
}
v_reusejp_3271_:
{
return v___x_3272_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instOption(lean_object* v_00_u03b1_3288_, lean_object* v_inst_3289_){
_start:
{
lean_object* v___x_3290_; 
v___x_3290_ = l_Lean_Elab_ConfigEval_EvalExpr_instOption___redArg(v_inst_3289_);
return v___x_3290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0(lean_object* v_evalExpr_3291_, lean_object* v_e_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
uint8_t v___x_3298_; 
v___x_3298_ = 0;
return l_Lean_Elab_ConfigEval_EvalExpr_evalListExpr___redArg(v_evalExpr_3291_, v_e_3292_, v___x_3298_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0___boxed(lean_object* v_evalExpr_3301_, lean_object* v_e_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v_res_3308_; 
{
struct lean_results_1 _res = l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0(v_evalExpr_3301_, v_e_3302_, v___y_3303_, v___y_3304_, v___y_3305_, v___y_3306_);
v_res_3308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3308_, 0, _res.v0);
}
lean_dec(v___y_3306_);
lean_dec_ref(v___y_3305_);
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
return v_res_3308_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg(lean_object* v_inst_3309_){
_start:
{
lean_object* v_evalExpr_3310_; lean_object* v_expectedType_x3f_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3332_; 
v_evalExpr_3310_ = lean_ctor_get(v_inst_3309_, 0);
v_expectedType_x3f_3311_ = lean_ctor_get(v_inst_3309_, 1);
v_isSharedCheck_3332_ = !lean_is_exclusive(v_inst_3309_);
if (v_isSharedCheck_3332_ == 0)
{
v___x_3313_ = v_inst_3309_;
v_isShared_3314_ = v_isSharedCheck_3332_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_expectedType_x3f_3311_);
lean_inc(v_evalExpr_3310_);
lean_dec(v_inst_3309_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3332_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v___f_3315_; 
v___f_3315_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_3315_, 0, v_evalExpr_3310_);
if (!lean_is_scalar(v_expectedType_x3f_3311_))
{
lean_object* v_val_3319_; lean_object* v___x_3321_; uint8_t v_isShared_3322_; uint8_t v_isSharedCheck_3331_; 
v_val_3319_ = lean_ctor_get(v_expectedType_x3f_3311_, 0);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_expectedType_x3f_3311_);
if (v_isSharedCheck_3331_ == 0)
{
v___x_3321_ = v_expectedType_x3f_3311_;
v_isShared_3322_ = v_isSharedCheck_3331_;
goto v_resetjp_3320_;
}
else
{
lean_inc(v_val_3319_);
lean_dec(v_expectedType_x3f_3311_);
v___x_3321_ = lean_box(0);
v_isShared_3322_ = v_isSharedCheck_3331_;
goto v_resetjp_3320_;
}
v_resetjp_3320_:
{
lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3326_; 
v___x_3323_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1, &l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalListStx___redArg___closed__1);
v___x_3324_ = l_Lean_Expr_app___override(v___x_3323_, v_val_3319_);
if (v_isShared_3322_ == 0)
{
lean_ctor_set(v___x_3321_, 0, v___x_3324_);
v___x_3326_ = v___x_3321_;
goto v_reusejp_3325_;
}
else
{
lean_object* v_reuseFailAlloc_3330_; 
v_reuseFailAlloc_3330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3330_, 0, v___x_3324_);
v___x_3326_ = v_reuseFailAlloc_3330_;
goto v_reusejp_3325_;
}
v_reusejp_3325_:
{
lean_object* v___x_3328_; 
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 1, v___x_3326_);
lean_ctor_set(v___x_3313_, 0, v___f_3315_);
v___x_3328_ = v___x_3313_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v___f_3315_);
lean_ctor_set(v_reuseFailAlloc_3329_, 1, v___x_3326_);
v___x_3328_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
return v___x_3328_;
}
}
}
}
else
{
lean_object* v___x_3317_; 
if (v_isShared_3314_ == 0)
{
lean_ctor_set(v___x_3313_, 0, v___f_3315_);
v___x_3317_ = v___x_3313_;
goto v_reusejp_3316_;
}
else
{
lean_object* v_reuseFailAlloc_3318_; 
v_reuseFailAlloc_3318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3318_, 0, v___f_3315_);
lean_ctor_set(v_reuseFailAlloc_3318_, 1, v_expectedType_x3f_3311_);
v___x_3317_ = v_reuseFailAlloc_3318_;
goto v_reusejp_3316_;
}
v_reusejp_3316_:
{
return v___x_3317_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instList(lean_object* v_00_u03b1_3333_, lean_object* v_inst_3334_){
_start:
{
lean_object* v___x_3335_; 
v___x_3335_ = l_Lean_Elab_ConfigEval_EvalExpr_instList___redArg(v_inst_3334_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instArray___redArg(lean_object* v_inst_3336_){
_start:
{
lean_object* v_evalExpr_3337_; lean_object* v_expectedType_x3f_3338_; lean_object* v___x_3340_; uint8_t v_isShared_3341_; uint8_t v_isSharedCheck_3359_; 
v_evalExpr_3337_ = lean_ctor_get(v_inst_3336_, 0);
v_expectedType_x3f_3338_ = lean_ctor_get(v_inst_3336_, 1);
v_isSharedCheck_3359_ = !lean_is_exclusive(v_inst_3336_);
if (v_isSharedCheck_3359_ == 0)
{
v___x_3340_ = v_inst_3336_;
v_isShared_3341_ = v_isSharedCheck_3359_;
goto v_resetjp_3339_;
}
else
{
lean_inc(v_expectedType_x3f_3338_);
lean_inc(v_evalExpr_3337_);
lean_dec(v_inst_3336_);
v___x_3340_ = lean_box(0);
v_isShared_3341_ = v_isSharedCheck_3359_;
goto v_resetjp_3339_;
}
v_resetjp_3339_:
{
lean_object* v___x_3342_; 
v___x_3342_ = lean_alloc_closure((void*)(l_Lean_Elab_ConfigEval_EvalExpr_evalArrayExpr___boxed), 8, 2);
lean_closure_set(v___x_3342_, 0, lean_box(0));
lean_closure_set(v___x_3342_, 1, v_evalExpr_3337_);
if (!lean_is_scalar(v_expectedType_x3f_3338_))
{
lean_object* v_val_3346_; lean_object* v___x_3348_; uint8_t v_isShared_3349_; uint8_t v_isSharedCheck_3358_; 
v_val_3346_ = lean_ctor_get(v_expectedType_x3f_3338_, 0);
v_isSharedCheck_3358_ = !lean_is_exclusive(v_expectedType_x3f_3338_);
if (v_isSharedCheck_3358_ == 0)
{
v___x_3348_ = v_expectedType_x3f_3338_;
v_isShared_3349_ = v_isSharedCheck_3358_;
goto v_resetjp_3347_;
}
else
{
lean_inc(v_val_3346_);
lean_dec(v_expectedType_x3f_3338_);
v___x_3348_ = lean_box(0);
v_isShared_3349_ = v_isSharedCheck_3358_;
goto v_resetjp_3347_;
}
v_resetjp_3347_:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3353_; 
v___x_3350_ = lean_obj_once(&l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2, &l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2_once, _init_l_Lean_Elab_ConfigEval_EvalTerm_evalArrayStx___redArg___closed__2);
v___x_3351_ = l_Lean_Expr_app___override(v___x_3350_, v_val_3346_);
if (v_isShared_3349_ == 0)
{
lean_ctor_set(v___x_3348_, 0, v___x_3351_);
v___x_3353_ = v___x_3348_;
goto v_reusejp_3352_;
}
else
{
lean_object* v_reuseFailAlloc_3357_; 
v_reuseFailAlloc_3357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3357_, 0, v___x_3351_);
v___x_3353_ = v_reuseFailAlloc_3357_;
goto v_reusejp_3352_;
}
v_reusejp_3352_:
{
lean_object* v___x_3355_; 
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 1, v___x_3353_);
lean_ctor_set(v___x_3340_, 0, v___x_3342_);
v___x_3355_ = v___x_3340_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3356_, 1, v___x_3353_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
}
else
{
lean_object* v___x_3344_; 
if (v_isShared_3341_ == 0)
{
lean_ctor_set(v___x_3340_, 0, v___x_3342_);
v___x_3344_ = v___x_3340_;
goto v_reusejp_3343_;
}
else
{
lean_object* v_reuseFailAlloc_3345_; 
v_reuseFailAlloc_3345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3345_, 0, v___x_3342_);
lean_ctor_set(v_reuseFailAlloc_3345_, 1, v_expectedType_x3f_3338_);
v___x_3344_ = v_reuseFailAlloc_3345_;
goto v_reusejp_3343_;
}
v_reusejp_3343_:
{
return v___x_3344_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_ConfigEval_EvalExpr_instArray(lean_object* v_00_u03b1_3360_, lean_object* v_inst_3361_){
_start:
{
lean_object* v___x_3362_; 
v___x_3362_ = l_Lean_Elab_ConfigEval_EvalExpr_instArray___redArg(v_inst_3361_);
return v___x_3362_;
}
}
lean_object* runtime_initialize_Lean_Elab_ConfigEval_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_ConfigEval_Instances(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_ConfigEval_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_ConfigEval_EvalTerm_instBool = _init_l_Lean_Elab_ConfigEval_EvalTerm_instBool();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instBool);
l_Lean_Elab_ConfigEval_EvalTerm_instNat = _init_l_Lean_Elab_ConfigEval_EvalTerm_instNat();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instNat);
l_Lean_Elab_ConfigEval_EvalTerm_instInt = _init_l_Lean_Elab_ConfigEval_EvalTerm_instInt();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instInt);
l_Lean_Elab_ConfigEval_EvalTerm_instString = _init_l_Lean_Elab_ConfigEval_EvalTerm_instString();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instString);
l_Lean_Elab_ConfigEval_EvalTerm_instName = _init_l_Lean_Elab_ConfigEval_EvalTerm_instName();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instName);
l_Lean_Elab_ConfigEval_EvalTerm_instDataValue = _init_l_Lean_Elab_ConfigEval_EvalTerm_instDataValue();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalTerm_instDataValue);
l_Lean_Elab_ConfigEval_EvalExpr_instBool = _init_l_Lean_Elab_ConfigEval_EvalExpr_instBool();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalExpr_instBool);
l_Lean_Elab_ConfigEval_EvalExpr_instNat = _init_l_Lean_Elab_ConfigEval_EvalExpr_instNat();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalExpr_instNat);
l_Lean_Elab_ConfigEval_EvalExpr_instInt = _init_l_Lean_Elab_ConfigEval_EvalExpr_instInt();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalExpr_instInt);
l_Lean_Elab_ConfigEval_EvalExpr_instString = _init_l_Lean_Elab_ConfigEval_EvalExpr_instString();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalExpr_instString);
l_Lean_Elab_ConfigEval_EvalExpr_instName = _init_l_Lean_Elab_ConfigEval_EvalExpr_instName();
lean_mark_persistent(l_Lean_Elab_ConfigEval_EvalExpr_instName);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_ConfigEval_Instances(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_ConfigEval_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_ConfigEval_Instances(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_ConfigEval_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_ConfigEval_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_ConfigEval_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_ConfigEval_Instances(builtin);
}
#ifdef __cplusplus
}
#endif
