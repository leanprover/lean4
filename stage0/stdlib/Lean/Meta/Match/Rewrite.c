// Lean compiler output
// Module: Lean.Meta.Match.Rewrite
// Imports: public import Lean.Meta.Tactic.Simp.Types import Lean.Meta.Tactic.Assumption import Lean.Meta.Tactic.Refl import Lean.Meta.Tactic.Simp.Rewrite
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
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
uint8_t l_Lean_Meta_isMatcherAppCore(lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_reduceRecMatcher_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* lean_get_congr_match_equations_for(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Simp_isEqnThmHypothesis(lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assumption(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_hrefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_heqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_refl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_get_num_heartbeats();
lean_object* lean_io_mono_nanos_now();
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_rwIfWith___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__0 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__0_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__1 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__1_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__2 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__2_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__2_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__3 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__3_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__4 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__4_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__4_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__5 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__5_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ite_eq_right"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__6 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__6_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 39, 8, 237, 213, 91, 107, 69)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__7 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__7_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ite_eq_left"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__8 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__8_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__8_value),LEAN_SCALAR_PTR_LITERAL(224, 237, 116, 5, 155, 59, 56, 160)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__9 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__9_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "dite_eq_right"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__10 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__10_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__10_value),LEAN_SCALAR_PTR_LITERAL(138, 158, 15, 234, 166, 144, 231, 97)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__11 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__11_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "dite_eq_left"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__12 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__12_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__12_value),LEAN_SCALAR_PTR_LITERAL(239, 169, 41, 13, 119, 67, 249, 86)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__13 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__13_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__14 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__14_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__15 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__15_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__14_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwIfWith___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_rwIfWith___closed__15_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__16 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__16_value;
static lean_once_cell_t l_Lean_Meta_rwIfWith___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwIfWith___closed__17;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__18 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__18_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__14_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwIfWith___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_rwIfWith___closed__18_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__19 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__19_value;
static lean_once_cell_t l_Lean_Meta_rwIfWith___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwIfWith___closed__20;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "cond_neg"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__21 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__21_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__14_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwIfWith___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_rwIfWith___closed__21_value),LEAN_SCALAR_PTR_LITERAL(49, 12, 112, 38, 148, 75, 173, 29)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__22 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__22_value;
static const lean_string_object l_Lean_Meta_rwIfWith___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "cond_pos"};
static const lean_object* l_Lean_Meta_rwIfWith___closed__23 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__23_value;
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwIfWith___closed__14_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_rwIfWith___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwIfWith___closed__24_value_aux_0),((lean_object*)&l_Lean_Meta_rwIfWith___closed__23_value),LEAN_SCALAR_PTR_LITERAL(92, 34, 41, 42, 220, 235, 208, 212)}};
static const lean_object* l_Lean_Meta_rwIfWith___closed__24 = (const lean_object*)&l_Lean_Meta_rwIfWith___closed__24_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwIfWith(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwIfWith___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_rwMatcher___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "rewriting with "};
static const lean_object* l_Lean_Meta_rwMatcher___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__1___closed__1;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " in"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__1___closed__2_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__1___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Failed to resolve `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Failed to discharge `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Could not un-HEq `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`:"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__3;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__4 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__5;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Not all hypotheses of `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__6 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__6_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__7;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "` could be discharged: "};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__8 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__8_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__9;
static const lean_array_object l_Lean_Meta_rwMatcher___lam__2___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__10 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__10_value;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Left-hand side `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__11 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__11_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__12;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "` of `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__13 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__13_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__14;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` does not apply to `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__15 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__15_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__16;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__17 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__17_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___lam__2___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__17_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__18 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__18_value;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__19 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__19_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___lam__2___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__19_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__20 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__20_value;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Type of `"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__21 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__21_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__22;
static const lean_string_object l_Lean_Meta_rwMatcher___lam__2___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "` is not an equality"};
static const lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__23 = (const lean_object*)&l_Lean_Meta_rwMatcher___lam__2___closed__23_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___lam__2___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___lam__2___closed__24;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__3(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_rwMatcher___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PSum"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__0 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__0_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__1 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__1_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___closed__0_value),LEAN_SCALAR_PTR_LITERAL(147, 224, 206, 173, 168, 27, 198, 53)}};
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwMatcher___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_rwMatcher___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 115, 173, 38, 27, 113, 160, 8)}};
static const lean_object* l_Lean_Meta_rwMatcher___closed__2 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__2_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PSigma"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__3 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__3_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___closed__3_value),LEAN_SCALAR_PTR_LITERAL(0, 171, 149, 177, 120, 131, 37, 223)}};
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwMatcher___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_rwMatcher___closed__1_value),LEAN_SCALAR_PTR_LITERAL(225, 129, 3, 119, 45, 252, 168, 83)}};
static const lean_object* l_Lean_Meta_rwMatcher___closed__4 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__4_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__5 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__5_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Match"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__6 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__6_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__7 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__7_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___closed__5_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwMatcher___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_rwMatcher___closed__6_value),LEAN_SCALAR_PTR_LITERAL(250, 1, 225, 180, 135, 246, 184, 244)}};
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_rwMatcher___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_rwMatcher___closed__7_value),LEAN_SCALAR_PTR_LITERAL(253, 56, 25, 25, 156, 146, 62, 130)}};
static const lean_object* l_Lean_Meta_rwMatcher___closed__8 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__8_value;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__9 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__9_value;
static const lean_ctor_object l_Lean_Meta_rwMatcher___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_rwMatcher___closed__9_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_rwMatcher___closed__10 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__10_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__11;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Not a matcher application:"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__12 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__12_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__13;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "When trying to reduce arm "};
static const lean_object* l_Lean_Meta_rwMatcher___closed__14 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__14_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__15;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", only "};
static const lean_object* l_Lean_Meta_rwMatcher___closed__16 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__16_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__17;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " equations for "};
static const lean_object* l_Lean_Meta_rwMatcher___closed__18 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__18_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__19;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Failed to apply "};
static const lean_object* l_Lean_Meta_rwMatcher___closed__20 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__20_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__21;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__22 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__22_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__23;
static const lean_string_object l_Lean_Meta_rwMatcher___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "eqProof has type"};
static const lean_object* l_Lean_Meta_rwMatcher___closed__24 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__24_value;
static lean_once_cell_t l_Lean_Meta_rwMatcher___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_rwMatcher___closed__25;
static const lean_array_object l_Lean_Meta_rwMatcher___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_rwMatcher___closed__26 = (const lean_object*)&l_Lean_Meta_rwMatcher___closed__26_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Meta_rwIfWith___closed__17(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_27_ = lean_box(0);
v___x_28_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__16));
v___x_29_ = l_Lean_mkConst(v___x_28_, v___x_27_);
return v___x_29_;
}
}
static lean_object* _init_l_Lean_Meta_rwIfWith___closed__20(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_box(0);
v___x_35_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__19));
v___x_36_ = l_Lean_mkConst(v___x_35_, v___x_34_);
return v___x_36_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwIfWith(lean_object* v_hc_45_, lean_object* v_e_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_){
_start:
{
lean_object* v___y_57_; uint8_t v___y_58_; 
lean_inc_ref(v_e_46_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_46_, v_a_48_);
v___y_57_ = _res.v0;
v___y_58_ = _res.v1;
}
if (v___y_58_ == 0)
{
lean_object* v___x_59_; uint8_t v___x_60_; 
v___x_59_ = l_Lean_Expr_cleanupAnnotations(v___y_57_);
lean_dec(v___y_57_);
v___x_60_ = l_Lean_Expr_isApp(v___x_59_);
if (v___x_60_ == 0)
{
lean_dec_ref(v___x_59_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_61_; uint8_t v___x_62_; 
v___x_61_ = l_Lean_Expr_appFnCleanup___redArg(v___x_59_);
v___x_62_ = l_Lean_Expr_isApp(v___x_61_);
if (v___x_62_ == 0)
{
lean_dec_ref(v___x_61_);
lean_dec_ref(v___x_59_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = l_Lean_Expr_appFnCleanup___redArg(v___x_61_);
v___x_64_ = l_Lean_Expr_isApp(v___x_63_);
if (v___x_64_ == 0)
{
lean_dec_ref(v___x_63_);
lean_dec_ref(v___x_61_);
lean_dec_ref(v___x_59_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_65_; uint8_t v___x_66_; 
v___x_65_ = l_Lean_Expr_appFnCleanup___redArg(v___x_63_);
v___x_66_ = l_Lean_Expr_isApp(v___x_65_);
if (v___x_66_ == 0)
{
lean_dec_ref(v___x_65_);
lean_dec_ref(v___x_63_);
lean_dec_ref(v___x_61_);
lean_dec_ref(v___x_59_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v_arg_67_; lean_object* v_arg_68_; lean_object* v_arg_69_; lean_object* v_arg_70_; lean_object* v___x_71_; lean_object* v___x_72_; uint8_t v___x_73_; 
v_arg_67_ = lean_ctor_get(v___x_59_, 1);
lean_inc_ref(v_arg_67_);
lean_dec_ref(v___x_59_);
v_arg_68_ = lean_ctor_get(v___x_61_, 1);
lean_inc_ref(v_arg_68_);
lean_dec_ref(v___x_61_);
v_arg_69_ = lean_ctor_get(v___x_63_, 1);
lean_inc_ref(v_arg_69_);
lean_dec_ref(v___x_63_);
v_arg_70_ = lean_ctor_get(v___x_65_, 1);
lean_inc_ref(v_arg_70_);
v___x_71_ = l_Lean_Expr_appFnCleanup___redArg(v___x_65_);
lean_dec_ref(v___x_65_);
v___x_72_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__1));
v___x_73_ = l_Lean_Expr_isConstOf(v___x_71_, v___x_72_);
if (v___x_73_ == 0)
{
uint8_t v___x_74_; 
v___x_74_ = l_Lean_Expr_isApp(v___x_71_);
if (v___x_74_ == 0)
{
lean_dec_ref(v___x_71_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v_arg_75_; lean_object* v___x_76_; lean_object* v___x_77_; uint8_t v___x_78_; 
v_arg_75_ = lean_ctor_get(v___x_71_, 1);
lean_inc_ref(v_arg_75_);
v___x_76_ = l_Lean_Expr_appFnCleanup___redArg(v___x_71_);
lean_dec_ref(v___x_71_);
v___x_77_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__3));
v___x_78_ = l_Lean_Expr_isConstOf(v___x_76_, v___x_77_);
if (v___x_78_ == 0)
{
lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__5));
v___x_80_ = l_Lean_Expr_isConstOf(v___x_76_, v___x_79_);
if (v___x_80_ == 0)
{
lean_dec_ref(v___x_76_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = l_Lean_Expr_constLevels_x21(v___x_76_);
lean_dec_ref(v___x_76_);
lean_inc_ref(v_hc_45_);
v___x_82_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_82_) == 0)
{
lean_object* v_a_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_136_; 
v_a_83_ = lean_ctor_get(v___x_82_, 0);
v_isSharedCheck_136_ = !lean_is_exclusive(v___x_82_);
if (v_isSharedCheck_136_ == 0)
{
v___x_85_ = v___x_82_;
v_isShared_86_ = v_isSharedCheck_136_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_a_83_);
lean_dec(v___x_82_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_136_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___y_87_; uint8_t v___y_88_; 
lean_inc_ref(v_arg_70_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_70_, v_a_83_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_87_ = _res.v0;
v___y_88_ = _res.v1;
}
if (v___y_88_ == 0)
{
uint8_t v___x_89_; 
v___x_89_ = lean_unbox(v___y_87_);
lean_dec(v___y_87_);
if (v___x_89_ == 0)
{
lean_object* v___x_90_; 
lean_del_object(v___x_85_);
lean_inc_ref(v_hc_45_);
v___x_90_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_116_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
v_isSharedCheck_116_ = !lean_is_exclusive(v___x_90_);
if (v_isSharedCheck_116_ == 0)
{
v___x_93_ = v___x_90_;
v_isShared_94_ = v_isSharedCheck_116_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_a_91_);
lean_dec(v___x_90_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_116_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_95_; lean_object* v___y_96_; uint8_t v___y_97_; 
lean_inc_ref(v_arg_70_);
v___x_95_ = l_Lean_mkNot(v_arg_70_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_95_, v_a_91_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
if (v___y_97_ == 0)
{
uint8_t v___x_98_; 
v___x_98_ = lean_unbox(v___y_96_);
lean_dec(v___y_96_);
if (v___x_98_ == 0)
{
lean_del_object(v___x_93_);
lean_dec(v___x_81_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_111_; 
lean_dec_ref(v_e_46_);
v___x_99_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__7));
v___x_100_ = l_Lean_mkConst(v___x_99_, v___x_81_);
v___x_101_ = lean_unsigned_to_nat(6u);
v___x_102_ = lean_mk_empty_array_with_capacity(v___x_101_);
v___x_103_ = lean_array_push(v___x_102_, v_arg_70_);
v___x_104_ = lean_array_push(v___x_103_, v_arg_69_);
v___x_105_ = lean_array_push(v___x_104_, v_hc_45_);
v___x_106_ = lean_array_push(v___x_105_, v_arg_75_);
v___x_107_ = lean_array_push(v___x_106_, v_arg_68_);
lean_inc_ref(v_arg_67_);
v___x_108_ = lean_array_push(v___x_107_, v_arg_67_);
v___x_109_ = l_Lean_mkAppN(v___x_100_, v___x_108_);
lean_dec_ref(v___x_108_);
if (v_isShared_94_ == 0)
{
lean_ctor_set_tag(v___x_93_, 1);
lean_ctor_set(v___x_93_, 0, v___x_109_);
v___x_111_ = v___x_93_;
goto v_reusejp_110_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_109_);
v___x_111_ = v_reuseFailAlloc_114_;
goto v_reusejp_110_;
}
v_reusejp_110_:
{
lean_object* v___x_112_; uint8_t v_tag_113_; 
v___x_112_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_112_, 0, v_arg_67_);
lean_ctor_set(v___x_112_, 1, v___x_111_);
lean_ctor_set_uint8(v___x_112_, sizeof(void*)*2, v___x_80_);
v_tag_113_ = 0;
struct lean_results_1 _res = {v___x_112_, v_tag_113_};
return _res;
}
}
}
else
{
uint8_t v_tag_115_; 
lean_del_object(v___x_93_);
lean_dec(v___x_81_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_115_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_115_};
return _res;
}
}
}
else
{
lean_object* v_a_117_; uint8_t v_tag_118_; 
lean_dec(v___x_81_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_117_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_117_);
lean_dec_ref_known(v___x_90_, 1);
v_tag_118_ = 1;
struct lean_results_1 _res = {v_a_117_, v_tag_118_};
return _res;
}
}
else
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_131_; 
lean_dec_ref(v_e_46_);
v___x_119_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__9));
v___x_120_ = l_Lean_mkConst(v___x_119_, v___x_81_);
v___x_121_ = lean_unsigned_to_nat(6u);
v___x_122_ = lean_mk_empty_array_with_capacity(v___x_121_);
v___x_123_ = lean_array_push(v___x_122_, v_arg_70_);
v___x_124_ = lean_array_push(v___x_123_, v_arg_69_);
v___x_125_ = lean_array_push(v___x_124_, v_hc_45_);
v___x_126_ = lean_array_push(v___x_125_, v_arg_75_);
lean_inc_ref(v_arg_68_);
v___x_127_ = lean_array_push(v___x_126_, v_arg_68_);
v___x_128_ = lean_array_push(v___x_127_, v_arg_67_);
v___x_129_ = l_Lean_mkAppN(v___x_120_, v___x_128_);
lean_dec_ref(v___x_128_);
if (v_isShared_86_ == 0)
{
lean_ctor_set_tag(v___x_85_, 1);
lean_ctor_set(v___x_85_, 0, v___x_129_);
v___x_131_ = v___x_85_;
goto v_reusejp_130_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_129_);
v___x_131_ = v_reuseFailAlloc_134_;
goto v_reusejp_130_;
}
v_reusejp_130_:
{
lean_object* v___x_132_; uint8_t v_tag_133_; 
v___x_132_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_132_, 0, v_arg_68_);
lean_ctor_set(v___x_132_, 1, v___x_131_);
lean_ctor_set_uint8(v___x_132_, sizeof(void*)*2, v___x_80_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v___x_132_, v_tag_133_};
return _res;
}
}
}
else
{
uint8_t v_tag_135_; 
lean_del_object(v___x_85_);
lean_dec(v___x_81_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_87_, v_tag_135_};
return _res;
}
}
}
else
{
lean_object* v_a_137_; uint8_t v_tag_138_; 
lean_dec(v___x_81_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_137_ = lean_ctor_get(v___x_82_, 0);
lean_inc(v_a_137_);
lean_dec_ref_known(v___x_82_, 1);
v_tag_138_ = 1;
struct lean_results_1 _res = {v_a_137_, v_tag_138_};
return _res;
}
}
}
else
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = l_Lean_Expr_constLevels_x21(v___x_76_);
lean_dec_ref(v___x_76_);
lean_inc_ref(v_hc_45_);
v___x_140_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_140_) == 0)
{
lean_object* v_a_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_202_; 
v_a_141_ = lean_ctor_get(v___x_140_, 0);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_202_ == 0)
{
v___x_143_ = v___x_140_;
v_isShared_144_ = v_isSharedCheck_202_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_a_141_);
lean_dec(v___x_140_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_202_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___y_145_; uint8_t v___y_146_; 
lean_inc_ref(v_arg_70_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_arg_70_, v_a_141_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_145_ = _res.v0;
v___y_146_ = _res.v1;
}
if (v___y_146_ == 0)
{
uint8_t v___x_147_; 
v___x_147_ = lean_unbox(v___y_145_);
lean_dec(v___y_145_);
if (v___x_147_ == 0)
{
lean_object* v___x_148_; 
lean_del_object(v___x_143_);
lean_inc_ref(v_hc_45_);
v___x_148_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_148_) == 0)
{
lean_object* v_a_149_; lean_object* v___x_151_; uint8_t v_isShared_152_; uint8_t v_isSharedCheck_178_; 
v_a_149_ = lean_ctor_get(v___x_148_, 0);
v_isSharedCheck_178_ = !lean_is_exclusive(v___x_148_);
if (v_isSharedCheck_178_ == 0)
{
v___x_151_ = v___x_148_;
v_isShared_152_ = v_isSharedCheck_178_;
goto v_resetjp_150_;
}
else
{
lean_inc(v_a_149_);
lean_dec(v___x_148_);
v___x_151_ = lean_box(0);
v_isShared_152_ = v_isSharedCheck_178_;
goto v_resetjp_150_;
}
v_resetjp_150_:
{
lean_object* v___x_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
lean_inc_ref(v_arg_70_);
v___x_153_ = l_Lean_mkNot(v_arg_70_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_153_, v_a_149_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
uint8_t v___x_156_; 
v___x_156_ = lean_unbox(v___y_154_);
lean_dec(v___y_154_);
if (v___x_156_ == 0)
{
lean_del_object(v___x_151_);
lean_dec(v___x_139_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
lean_dec_ref(v_e_46_);
v___x_157_ = lean_unsigned_to_nat(1u);
v___x_158_ = lean_mk_empty_array_with_capacity(v___x_157_);
lean_inc_ref(v_hc_45_);
v___x_159_ = lean_array_push(v___x_158_, v_hc_45_);
lean_inc_ref(v_arg_67_);
v___x_160_ = l_Lean_Expr_beta(v_arg_67_, v___x_159_);
v___x_161_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__11));
v___x_162_ = l_Lean_mkConst(v___x_161_, v___x_139_);
v___x_163_ = lean_unsigned_to_nat(6u);
v___x_164_ = lean_mk_empty_array_with_capacity(v___x_163_);
v___x_165_ = lean_array_push(v___x_164_, v_arg_70_);
v___x_166_ = lean_array_push(v___x_165_, v_arg_69_);
v___x_167_ = lean_array_push(v___x_166_, v_hc_45_);
v___x_168_ = lean_array_push(v___x_167_, v_arg_75_);
v___x_169_ = lean_array_push(v___x_168_, v_arg_68_);
v___x_170_ = lean_array_push(v___x_169_, v_arg_67_);
v___x_171_ = l_Lean_mkAppN(v___x_162_, v___x_170_);
lean_dec_ref(v___x_170_);
if (v_isShared_152_ == 0)
{
lean_ctor_set_tag(v___x_151_, 1);
lean_ctor_set(v___x_151_, 0, v___x_171_);
v___x_173_ = v___x_151_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_171_);
v___x_173_ = v_reuseFailAlloc_176_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; uint8_t v_tag_175_; 
v___x_174_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_174_, 0, v___x_160_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
lean_ctor_set_uint8(v___x_174_, sizeof(void*)*2, v___x_78_);
v_tag_175_ = 0;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
}
else
{
uint8_t v_tag_177_; 
lean_del_object(v___x_151_);
lean_dec(v___x_139_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_177_ = 1;
struct lean_results_1 _res = {v___y_154_, v_tag_177_};
return _res;
}
}
}
else
{
lean_object* v_a_179_; uint8_t v_tag_180_; 
lean_dec(v___x_139_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_179_ = lean_ctor_get(v___x_148_, 0);
lean_inc(v_a_179_);
lean_dec_ref_known(v___x_148_, 1);
v_tag_180_ = 1;
struct lean_results_1 _res = {v_a_179_, v_tag_180_};
return _res;
}
}
else
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
lean_dec_ref(v_e_46_);
v___x_181_ = lean_unsigned_to_nat(1u);
v___x_182_ = lean_mk_empty_array_with_capacity(v___x_181_);
lean_inc_ref(v_hc_45_);
v___x_183_ = lean_array_push(v___x_182_, v_hc_45_);
lean_inc_ref(v_arg_68_);
v___x_184_ = l_Lean_Expr_beta(v_arg_68_, v___x_183_);
v___x_185_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__13));
v___x_186_ = l_Lean_mkConst(v___x_185_, v___x_139_);
v___x_187_ = lean_unsigned_to_nat(6u);
v___x_188_ = lean_mk_empty_array_with_capacity(v___x_187_);
v___x_189_ = lean_array_push(v___x_188_, v_arg_70_);
v___x_190_ = lean_array_push(v___x_189_, v_arg_69_);
v___x_191_ = lean_array_push(v___x_190_, v_hc_45_);
v___x_192_ = lean_array_push(v___x_191_, v_arg_75_);
v___x_193_ = lean_array_push(v___x_192_, v_arg_68_);
v___x_194_ = lean_array_push(v___x_193_, v_arg_67_);
v___x_195_ = l_Lean_mkAppN(v___x_186_, v___x_194_);
lean_dec_ref(v___x_194_);
if (v_isShared_144_ == 0)
{
lean_ctor_set_tag(v___x_143_, 1);
lean_ctor_set(v___x_143_, 0, v___x_195_);
v___x_197_ = v___x_143_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_195_);
v___x_197_ = v_reuseFailAlloc_200_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_198_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_198_, 0, v___x_184_);
lean_ctor_set(v___x_198_, 1, v___x_197_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*2, v___x_78_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
}
else
{
uint8_t v_tag_201_; 
lean_del_object(v___x_143_);
lean_dec(v___x_139_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_201_ = 1;
struct lean_results_1 _res = {v___y_145_, v_tag_201_};
return _res;
}
}
}
else
{
lean_object* v_a_203_; uint8_t v_tag_204_; 
lean_dec(v___x_139_);
lean_dec_ref(v_arg_75_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_203_ = lean_ctor_get(v___x_140_, 0);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_140_, 1);
v_tag_204_ = 1;
struct lean_results_1 _res = {v_a_203_, v_tag_204_};
return _res;
}
}
}
}
else
{
lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_205_ = l_Lean_Expr_constLevels_x21(v___x_71_);
lean_dec_ref(v___x_71_);
lean_inc_ref(v_hc_45_);
v___x_206_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_206_) == 0)
{
lean_object* v_a_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_265_; 
v_a_207_ = lean_ctor_get(v___x_206_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_265_ == 0)
{
v___x_209_ = v___x_206_;
v_isShared_210_ = v_isSharedCheck_265_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_a_207_);
lean_dec(v___x_206_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_265_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; lean_object* v___y_212_; uint8_t v___y_213_; 
v___x_211_ = lean_obj_once(&l_Lean_Meta_rwIfWith___closed__17, &l_Lean_Meta_rwIfWith___closed__17_once, _init_l_Lean_Meta_rwIfWith___closed__17);
lean_inc_ref(v_arg_69_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_arg_69_, v___x_211_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_212_ = _res.v0;
v___y_213_ = _res.v1;
}
if (v___y_213_ == 0)
{
lean_object* v___y_214_; uint8_t v___y_215_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_207_, v___y_212_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
if (v___y_215_ == 0)
{
uint8_t v___x_216_; 
v___x_216_ = lean_unbox(v___y_214_);
lean_dec(v___y_214_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; 
lean_del_object(v___x_209_);
lean_inc_ref(v_hc_45_);
v___x_217_ = lean_infer_type(v_hc_45_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
if (lean_ptr_tag(v___x_217_) == 0)
{
lean_object* v_a_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_245_; 
v_a_218_ = lean_ctor_get(v___x_217_, 0);
v_isSharedCheck_245_ = !lean_is_exclusive(v___x_217_);
if (v_isSharedCheck_245_ == 0)
{
v___x_220_ = v___x_217_;
v_isShared_221_ = v_isSharedCheck_245_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_a_218_);
lean_dec(v___x_217_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_245_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___y_223_; uint8_t v___y_224_; 
v___x_222_ = lean_obj_once(&l_Lean_Meta_rwIfWith___closed__20, &l_Lean_Meta_rwIfWith___closed__20_once, _init_l_Lean_Meta_rwIfWith___closed__20);
lean_inc_ref(v_arg_69_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_arg_69_, v___x_222_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
if (v___y_224_ == 0)
{
lean_object* v___y_225_; uint8_t v___y_226_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_218_, v___y_223_, v_a_47_, v_a_48_, v_a_49_, v_a_50_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
uint8_t v___x_227_; 
v___x_227_ = lean_unbox(v___y_225_);
lean_dec(v___y_225_);
if (v___x_227_ == 0)
{
lean_del_object(v___x_220_);
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_hc_45_);
goto v___jp_52_;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_239_; 
lean_dec_ref(v_e_46_);
v___x_228_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__22));
v___x_229_ = l_Lean_mkConst(v___x_228_, v___x_205_);
v___x_230_ = lean_unsigned_to_nat(5u);
v___x_231_ = lean_mk_empty_array_with_capacity(v___x_230_);
v___x_232_ = lean_array_push(v___x_231_, v_arg_70_);
v___x_233_ = lean_array_push(v___x_232_, v_arg_69_);
v___x_234_ = lean_array_push(v___x_233_, v_arg_68_);
lean_inc_ref(v_arg_67_);
v___x_235_ = lean_array_push(v___x_234_, v_arg_67_);
v___x_236_ = lean_array_push(v___x_235_, v_hc_45_);
v___x_237_ = l_Lean_mkAppN(v___x_229_, v___x_236_);
lean_dec_ref(v___x_236_);
if (v_isShared_221_ == 0)
{
lean_ctor_set_tag(v___x_220_, 1);
lean_ctor_set(v___x_220_, 0, v___x_237_);
v___x_239_ = v___x_220_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_242_; 
v_reuseFailAlloc_242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_242_, 0, v___x_237_);
v___x_239_ = v_reuseFailAlloc_242_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
lean_object* v___x_240_; uint8_t v_tag_241_; 
v___x_240_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_240_, 0, v_arg_67_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
lean_ctor_set_uint8(v___x_240_, sizeof(void*)*2, v___x_73_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
}
}
else
{
uint8_t v_tag_243_; 
lean_del_object(v___x_220_);
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_243_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_243_};
return _res;
}
}
else
{
uint8_t v_tag_244_; 
lean_del_object(v___x_220_);
lean_dec(v_a_218_);
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_244_ = 1;
struct lean_results_1 _res = {v___y_223_, v_tag_244_};
return _res;
}
}
}
else
{
lean_object* v_a_246_; uint8_t v_tag_247_; 
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_246_ = lean_ctor_get(v___x_217_, 0);
lean_inc(v_a_246_);
lean_dec_ref_known(v___x_217_, 1);
v_tag_247_ = 1;
struct lean_results_1 _res = {v_a_246_, v_tag_247_};
return _res;
}
}
else
{
lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
lean_dec_ref(v_e_46_);
v___x_248_ = ((lean_object*)(l_Lean_Meta_rwIfWith___closed__24));
v___x_249_ = l_Lean_mkConst(v___x_248_, v___x_205_);
v___x_250_ = lean_unsigned_to_nat(5u);
v___x_251_ = lean_mk_empty_array_with_capacity(v___x_250_);
v___x_252_ = lean_array_push(v___x_251_, v_arg_70_);
v___x_253_ = lean_array_push(v___x_252_, v_arg_69_);
lean_inc_ref(v_arg_68_);
v___x_254_ = lean_array_push(v___x_253_, v_arg_68_);
v___x_255_ = lean_array_push(v___x_254_, v_arg_67_);
v___x_256_ = lean_array_push(v___x_255_, v_hc_45_);
v___x_257_ = l_Lean_mkAppN(v___x_249_, v___x_256_);
lean_dec_ref(v___x_256_);
if (v_isShared_210_ == 0)
{
lean_ctor_set_tag(v___x_209_, 1);
lean_ctor_set(v___x_209_, 0, v___x_257_);
v___x_259_ = v___x_209_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v___x_257_);
v___x_259_ = v_reuseFailAlloc_262_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___x_260_; uint8_t v_tag_261_; 
v___x_260_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_260_, 0, v_arg_68_);
lean_ctor_set(v___x_260_, 1, v___x_259_);
lean_ctor_set_uint8(v___x_260_, sizeof(void*)*2, v___x_73_);
v_tag_261_ = 0;
struct lean_results_1 _res = {v___x_260_, v_tag_261_};
return _res;
}
}
}
else
{
uint8_t v_tag_263_; 
lean_del_object(v___x_209_);
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_263_};
return _res;
}
}
else
{
uint8_t v_tag_264_; 
lean_del_object(v___x_209_);
lean_dec(v_a_207_);
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_212_, v_tag_264_};
return _res;
}
}
}
else
{
lean_object* v_a_266_; uint8_t v_tag_267_; 
lean_dec(v___x_205_);
lean_dec_ref(v_arg_70_);
lean_dec_ref(v_arg_69_);
lean_dec_ref(v_arg_68_);
lean_dec_ref(v_arg_67_);
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_a_266_ = lean_ctor_get(v___x_206_, 0);
lean_inc(v_a_266_);
lean_dec_ref_known(v___x_206_, 1);
v_tag_267_ = 1;
struct lean_results_1 _res = {v_a_266_, v_tag_267_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_268_; 
lean_dec_ref(v_e_46_);
lean_dec_ref(v_hc_45_);
v_tag_268_ = 1;
struct lean_results_1 _res = {v___y_57_, v_tag_268_};
return _res;
}
v___jp_52_:
{
lean_object* v___x_53_; uint8_t v___x_54_; lean_object* v___x_55_; uint8_t v_tag_56_; 
v___x_53_ = lean_box(0);
v___x_54_ = 1;
v___x_55_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_55_, 0, v_e_46_);
lean_ctor_set(v___x_55_, 1, v___x_53_);
lean_ctor_set_uint8(v___x_55_, sizeof(void*)*2, v___x_54_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v___x_55_, v_tag_56_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwIfWith___boxed(lean_object* v_hc_269_, lean_object* v_e_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_Meta_rwIfWith(v_hc_269_, v_e_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
lean_dec(v_a_272_);
lean_dec_ref(v_a_271_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg(lean_object* v_e_277_, lean_object* v___y_278_){
_start:
{
lean_object* v___x_280_; lean_object* v_env_281_; uint8_t v___x_282_; uint8_t v_tag_283_; lean_object* v___x_284_; 
v___x_280_ = lean_st_ref_get(v___y_278_);
v_env_281_ = lean_ctor_get(v___x_280_, 0);
lean_inc_ref(v_env_281_);
lean_dec(v___x_280_);
v___x_282_ = l_Lean_Meta_isMatcherAppCore(v_env_281_, v_e_277_);
lean_dec_ref(v_env_281_);
v_tag_283_ = 0;
v___x_284_ = lean_box(v___x_282_);
struct lean_results_1 _res = {v___x_284_, v_tag_283_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg___boxed(lean_object* v_e_285_, lean_object* v___y_286_, lean_object* v___y_287_){
_start:
{
lean_object* v_res_288_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg(v_e_285_, v___y_286_);
v_res_288_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_288_, 0, _res.v0);
}
lean_dec(v___y_286_);
lean_dec_ref(v_e_285_);
return v_res_288_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2(lean_object* v_e_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
return l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg(v_e_289_, v___y_293_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___boxed(lean_object* v_e_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_){
_start:
{
lean_object* v_res_303_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2(v_e_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_res_303_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_303_, 0, _res.v0);
}
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
lean_dec_ref(v_e_297_);
return v_res_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(lean_object* v_e_304_, lean_object* v___y_305_){
_start:
{
uint8_t v___x_307_; 
v___x_307_ = l_Lean_Expr_hasMVar(v_e_304_);
if (v___x_307_ == 0)
{
uint8_t v_tag_308_; 
v_tag_308_ = 0;
struct lean_results_1 _res = {v_e_304_, v_tag_308_};
return _res;
}
else
{
lean_object* v___x_309_; lean_object* v_mctx_310_; lean_object* v___x_311_; lean_object* v_fst_312_; lean_object* v_snd_313_; lean_object* v___x_314_; lean_object* v_cache_315_; lean_object* v_zetaDeltaFVarIds_316_; lean_object* v_postponed_317_; lean_object* v_diag_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_327_; 
v___x_309_ = lean_st_ref_get(v___y_305_);
v_mctx_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc_ref(v_mctx_310_);
lean_dec(v___x_309_);
v___x_311_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_304_, v_mctx_310_);
v_fst_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_fst_312_);
v_snd_313_ = lean_ctor_get(v___x_311_, 1);
lean_inc(v_snd_313_);
lean_dec_ref(v___x_311_);
v___x_314_ = lean_st_ref_take(v___y_305_);
v_cache_315_ = lean_ctor_get(v___x_314_, 1);
v_zetaDeltaFVarIds_316_ = lean_ctor_get(v___x_314_, 2);
v_postponed_317_ = lean_ctor_get(v___x_314_, 3);
v_diag_318_ = lean_ctor_get(v___x_314_, 4);
v_isSharedCheck_327_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_327_ == 0)
{
lean_object* v_unused_328_; 
v_unused_328_ = lean_ctor_get(v___x_314_, 0);
lean_dec(v_unused_328_);
v___x_320_ = v___x_314_;
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_diag_318_);
lean_inc(v_postponed_317_);
lean_inc(v_zetaDeltaFVarIds_316_);
lean_inc(v_cache_315_);
lean_dec(v___x_314_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_327_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v___x_323_; 
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 0, v_snd_313_);
v___x_323_ = v___x_320_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_326_; 
v_reuseFailAlloc_326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_326_, 0, v_snd_313_);
lean_ctor_set(v_reuseFailAlloc_326_, 1, v_cache_315_);
lean_ctor_set(v_reuseFailAlloc_326_, 2, v_zetaDeltaFVarIds_316_);
lean_ctor_set(v_reuseFailAlloc_326_, 3, v_postponed_317_);
lean_ctor_set(v_reuseFailAlloc_326_, 4, v_diag_318_);
v___x_323_ = v_reuseFailAlloc_326_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
lean_object* v___x_324_; uint8_t v_tag_325_; 
v___x_324_ = lean_st_ref_put(v___y_305_, v___x_323_);
v_tag_325_ = 0;
struct lean_results_1 _res = {v_fst_312_, v_tag_325_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg___boxed(lean_object* v_e_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
lean_object* v_res_332_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v_e_329_, v___y_330_);
v_res_332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_332_, 0, _res.v0);
}
lean_dec(v___y_330_);
return v_res_332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5(lean_object* v_e_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v_e_333_, v___y_335_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___boxed(lean_object* v_e_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_, lean_object* v___y_345_, lean_object* v___y_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5(v_e_341_, v___y_342_, v___y_343_, v___y_344_, v___y_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v___y_345_);
lean_dec_ref(v___y_344_);
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
return v_res_347_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_348_ = lean_unsigned_to_nat(32u);
v___x_349_ = lean_mk_empty_array_with_capacity(v___x_348_);
v___x_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
return v___x_350_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1(void){
_start:
{
size_t v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_351_ = ((size_t)5ULL);
v___x_352_ = lean_unsigned_to_nat(0u);
v___x_353_ = lean_unsigned_to_nat(32u);
v___x_354_ = lean_mk_empty_array_with_capacity(v___x_353_);
v___x_355_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__0);
v___x_356_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v___x_354_);
lean_ctor_set(v___x_356_, 2, v___x_352_);
lean_ctor_set(v___x_356_, 3, v___x_352_);
lean_ctor_set_usize(v___x_356_, 4, v___x_351_);
return v___x_356_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg(lean_object* v___y_357_){
_start:
{
lean_object* v___x_359_; lean_object* v_traceState_360_; lean_object* v_traces_361_; lean_object* v___x_362_; lean_object* v_traceState_363_; lean_object* v_env_364_; lean_object* v_nextMacroScope_365_; lean_object* v_ngen_366_; lean_object* v_auxDeclNGen_367_; lean_object* v_cache_368_; lean_object* v_recordedDeps_369_; lean_object* v_messages_370_; lean_object* v_infoState_371_; lean_object* v_snapshotTasks_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_391_; 
v___x_359_ = lean_st_ref_get(v___y_357_);
v_traceState_360_ = lean_ctor_get(v___x_359_, 4);
lean_inc_ref(v_traceState_360_);
lean_dec(v___x_359_);
v_traces_361_ = lean_ctor_get(v_traceState_360_, 0);
lean_inc_ref(v_traces_361_);
lean_dec_ref(v_traceState_360_);
v___x_362_ = lean_st_ref_take(v___y_357_);
v_traceState_363_ = lean_ctor_get(v___x_362_, 4);
v_env_364_ = lean_ctor_get(v___x_362_, 0);
v_nextMacroScope_365_ = lean_ctor_get(v___x_362_, 1);
v_ngen_366_ = lean_ctor_get(v___x_362_, 2);
v_auxDeclNGen_367_ = lean_ctor_get(v___x_362_, 3);
v_cache_368_ = lean_ctor_get(v___x_362_, 5);
v_recordedDeps_369_ = lean_ctor_get(v___x_362_, 6);
v_messages_370_ = lean_ctor_get(v___x_362_, 7);
v_infoState_371_ = lean_ctor_get(v___x_362_, 8);
v_snapshotTasks_372_ = lean_ctor_get(v___x_362_, 9);
v_isSharedCheck_391_ = !lean_is_exclusive(v___x_362_);
if (v_isSharedCheck_391_ == 0)
{
v___x_374_ = v___x_362_;
v_isShared_375_ = v_isSharedCheck_391_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_snapshotTasks_372_);
lean_inc(v_infoState_371_);
lean_inc(v_messages_370_);
lean_inc(v_recordedDeps_369_);
lean_inc(v_cache_368_);
lean_inc(v_traceState_363_);
lean_inc(v_auxDeclNGen_367_);
lean_inc(v_ngen_366_);
lean_inc(v_nextMacroScope_365_);
lean_inc(v_env_364_);
lean_dec(v___x_362_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_391_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
uint64_t v_tid_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_389_; 
v_tid_376_ = lean_ctor_get_uint64(v_traceState_363_, sizeof(void*)*1);
v_isSharedCheck_389_ = !lean_is_exclusive(v_traceState_363_);
if (v_isSharedCheck_389_ == 0)
{
lean_object* v_unused_390_; 
v_unused_390_ = lean_ctor_get(v_traceState_363_, 0);
lean_dec(v_unused_390_);
v___x_378_ = v_traceState_363_;
v_isShared_379_ = v_isSharedCheck_389_;
goto v_resetjp_377_;
}
else
{
lean_dec(v_traceState_363_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_389_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_380_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___closed__1);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v___x_380_);
v___x_382_ = v___x_378_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_380_);
lean_ctor_set_uint64(v_reuseFailAlloc_388_, sizeof(void*)*1, v_tid_376_);
v___x_382_ = v_reuseFailAlloc_388_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
lean_object* v___x_384_; 
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 4, v___x_382_);
v___x_384_ = v___x_374_;
goto v_reusejp_383_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_env_364_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v_nextMacroScope_365_);
lean_ctor_set(v_reuseFailAlloc_387_, 2, v_ngen_366_);
lean_ctor_set(v_reuseFailAlloc_387_, 3, v_auxDeclNGen_367_);
lean_ctor_set(v_reuseFailAlloc_387_, 4, v___x_382_);
lean_ctor_set(v_reuseFailAlloc_387_, 5, v_cache_368_);
lean_ctor_set(v_reuseFailAlloc_387_, 6, v_recordedDeps_369_);
lean_ctor_set(v_reuseFailAlloc_387_, 7, v_messages_370_);
lean_ctor_set(v_reuseFailAlloc_387_, 8, v_infoState_371_);
lean_ctor_set(v_reuseFailAlloc_387_, 9, v_snapshotTasks_372_);
v___x_384_ = v_reuseFailAlloc_387_;
goto v_reusejp_383_;
}
v_reusejp_383_:
{
lean_object* v___x_385_; uint8_t v_tag_386_; 
v___x_385_ = lean_st_ref_put(v___y_357_, v___x_384_);
v_tag_386_ = 0;
struct lean_results_1 _res = {v_traces_361_, v_tag_386_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg___boxed(lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg(v___y_392_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v___y_392_);
return v_res_394_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10(lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg(v___y_398_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___boxed(lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10(v___y_402_, v___y_403_, v___y_404_, v___y_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v___y_405_);
lean_dec_ref(v___y_404_);
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
return v_res_407_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(lean_object* v_opts_408_, lean_object* v_opt_409_){
_start:
{
lean_object* v_name_410_; lean_object* v_defValue_411_; lean_object* v_map_412_; lean_object* v___x_413_; 
v_name_410_ = lean_ctor_get(v_opt_409_, 0);
v_defValue_411_ = lean_ctor_get(v_opt_409_, 1);
v_map_412_ = lean_ctor_get(v_opts_408_, 0);
v___x_413_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_412_, v_name_410_);
if (!lean_is_scalar(v___x_413_))
{
lean_object* v_val_415_; 
v_val_415_ = lean_ctor_get(v___x_413_, 0);
lean_inc(v_val_415_);
lean_dec_ref_known(v___x_413_, 1);
if (lean_obj_tag(v_val_415_) == 1)
{
uint8_t v_v_416_; 
v_v_416_ = lean_ctor_get_uint8(v_val_415_, 0);
lean_dec_ref_known(v_val_415_, 0);
return v_v_416_;
}
else
{
uint8_t v___x_417_; 
lean_dec(v_val_415_);
v___x_417_ = lean_unbox(v_defValue_411_);
return v___x_417_;
}
}
else
{
uint8_t v___x_414_; 
v___x_414_ = lean_unbox(v_defValue_411_);
return v___x_414_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11___boxed(lean_object* v_opts_418_, lean_object* v_opt_419_){
_start:
{
uint8_t v_res_420_; lean_object* v_r_421_; 
v_res_420_ = l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(v_opts_418_, v_opt_419_);
lean_dec_ref(v_opt_419_);
lean_dec_ref(v_opts_418_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__0(lean_object* v_e_422_, uint8_t v___x_423_, lean_object* v_____r_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_, lean_object* v___y_428_){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; uint8_t v_tag_433_; 
v___x_430_ = lean_box(0);
v___x_431_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_431_, 0, v_e_422_);
lean_ctor_set(v___x_431_, 1, v___x_430_);
lean_ctor_set_uint8(v___x_431_, sizeof(void*)*2, v___x_423_);
v___x_432_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_432_, 0, v___x_431_);
v_tag_433_ = 0;
struct lean_results_1 _res = {v___x_432_, v_tag_433_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__0___boxed(lean_object* v_e_434_, lean_object* v___x_435_, lean_object* v_____r_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
uint8_t v___x_85105__boxed_442_; lean_object* v_res_443_; 
v___x_85105__boxed_442_ = lean_unbox(v___x_435_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__0(v_e_434_, v___x_85105__boxed_442_, v_____r_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
lean_dec(v___y_438_);
lean_dec_ref(v___y_437_);
return v_res_443_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__1___closed__1(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__1___closed__0));
v___x_446_ = l_Lean_stringToMessageData(v___x_445_);
return v___x_446_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__1___closed__3(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__1___closed__2));
v___x_449_ = l_Lean_stringToMessageData(v___x_448_);
return v___x_449_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__1(lean_object* v___x_450_, uint8_t v___x_451_, lean_object* v_e_452_, lean_object* v_x_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v_tag_466_; 
v___x_459_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__1___closed__1, &l_Lean_Meta_rwMatcher___lam__1___closed__1_once, _init_l_Lean_Meta_rwMatcher___lam__1___closed__1);
v___x_460_ = l_Lean_MessageData_ofConstName(v___x_450_, v___x_451_);
v___x_461_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_461_, 0, v___x_459_);
lean_ctor_set(v___x_461_, 1, v___x_460_);
v___x_462_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__1___closed__3, &l_Lean_Meta_rwMatcher___lam__1___closed__3_once, _init_l_Lean_Meta_rwMatcher___lam__1___closed__3);
v___x_463_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_461_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
v___x_464_ = l_Lean_indentExpr(v_e_452_);
v___x_465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_465_, 0, v___x_463_);
lean_ctor_set(v___x_465_, 1, v___x_464_);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__1___boxed(lean_object* v___x_467_, lean_object* v___x_468_, lean_object* v_e_469_, lean_object* v_x_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
uint8_t v___x_85148__boxed_476_; lean_object* v_res_477_; 
v___x_85148__boxed_476_ = lean_unbox(v___x_468_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__1(v___x_467_, v___x_85148__boxed_476_, v_e_469_, v_x_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec_ref(v_x_470_);
return v_res_477_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(lean_object* v_msgData_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_){
_start:
{
lean_object* v___x_484_; lean_object* v_env_485_; uint8_t v___x_486_; lean_object* v_env_487_; lean_object* v___x_488_; lean_object* v_toCold_489_; lean_object* v_mctx_490_; lean_object* v_lctx_491_; lean_object* v_options_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v_tag_495_; 
v___x_484_ = lean_st_ref_get(v___y_482_);
v_env_485_ = lean_ctor_get(v___x_484_, 0);
lean_inc_ref(v_env_485_);
lean_dec(v___x_484_);
v___x_486_ = 0;
v_env_487_ = l_Lean_Environment_setRecordingDeps(v_env_485_, v___x_486_);
v___x_488_ = lean_st_ref_get(v___y_480_);
v_toCold_489_ = lean_ctor_get(v___y_481_, 0);
v_mctx_490_ = lean_ctor_get(v___x_488_, 0);
lean_inc_ref(v_mctx_490_);
lean_dec(v___x_488_);
v_lctx_491_ = lean_ctor_get(v___y_479_, 2);
v_options_492_ = lean_ctor_get(v_toCold_489_, 2);
lean_inc_ref(v_options_492_);
lean_inc_ref(v_lctx_491_);
v___x_493_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_493_, 0, v_env_487_);
lean_ctor_set(v___x_493_, 1, v_mctx_490_);
lean_ctor_set(v___x_493_, 2, v_lctx_491_);
lean_ctor_set(v___x_493_, 3, v_options_492_);
v___x_494_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_494_, 0, v___x_493_);
lean_ctor_set(v___x_494_, 1, v_msgData_478_);
v_tag_495_ = 0;
struct lean_results_1 _res = {v___x_494_, v_tag_495_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4___boxed(lean_object* v_msgData_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(v_msgData_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(lean_object* v_msg_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_ref_509_; lean_object* v___y_510_; uint8_t v___y_511_; lean_object* v___x_512_; uint8_t v_tag_513_; 
v_ref_509_ = lean_ctor_get(v___y_506_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(v_msg_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_);
v___y_510_ = _res.v0;
v___y_511_ = _res.v1;
}
lean_inc(v_ref_509_);
v___x_512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_512_, 0, v_ref_509_);
lean_ctor_set(v___x_512_, 1, v___y_510_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___x_512_, v_tag_513_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg___boxed(lean_object* v_msg_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
lean_object* v_res_520_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v_msg_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_res_520_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_520_, 0, _res.v0);
}
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
return v_res_520_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg(lean_object* v_keys_521_, lean_object* v_k_522_, uint8_t v_miss_523_, size_t v_i_524_){
_start:
{
size_t v___x_525_; uint8_t v___x_526_; 
v___x_525_ = lean_array_size(v_keys_521_);
v___x_526_ = lean_usize_dec_lt(v_i_524_, v___x_525_);
if (v___x_526_ == 0)
{
return v_miss_523_;
}
else
{
lean_object* v_key_527_; uint8_t v___x_528_; 
v_key_527_ = lean_array_uget_borrowed(v_keys_521_, v_i_524_);
v___x_528_ = l_Lean_instBEqMVarId_beq(v_k_522_, v_key_527_);
if (v___x_528_ == 0)
{
size_t v___x_529_; size_t v___x_530_; 
v___x_529_ = ((size_t)1ULL);
v___x_530_ = lean_usize_add(v_i_524_, v___x_529_);
v_i_524_ = v___x_530_;
goto _start;
}
else
{
return v___x_528_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg___boxed(lean_object* v_keys_532_, lean_object* v_k_533_, lean_object* v_miss_534_, lean_object* v_i_535_){
_start:
{
uint8_t v_miss_boxed_536_; size_t v_i_boxed_537_; uint8_t v_res_538_; lean_object* v_r_539_; 
v_miss_boxed_536_ = lean_unbox(v_miss_534_);
v_i_boxed_537_ = lean_unbox_usize(v_i_535_);
lean_dec(v_i_535_);
v_res_538_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg(v_keys_532_, v_k_533_, v_miss_boxed_536_, v_i_boxed_537_);
lean_dec(v_k_533_);
lean_dec_ref(v_keys_532_);
v_r_539_ = lean_box(v_res_538_);
return v_r_539_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg(lean_object* v_x_540_, size_t v_x_541_, lean_object* v_x_542_){
_start:
{
if (lean_ptr_tag(v_x_540_) == 0)
{
lean_object* v_es_543_; lean_object* v___x_544_; size_t v___x_545_; size_t v___x_546_; lean_object* v_j_547_; lean_object* v___x_548_; 
v_es_543_ = lean_ctor_get(v_x_540_, 0);
v___x_544_ = lean_box(2);
v___x_545_ = ((size_t)31ULL);
v___x_546_ = lean_usize_land(v_x_541_, v___x_545_);
v_j_547_ = lean_usize_to_nat(v___x_546_);
v___x_548_ = lean_array_get_borrowed(v___x_544_, v_es_543_, v_j_547_);
lean_dec(v_j_547_);
switch(lean_obj_tag(v___x_548_))
{
case 0:
{
lean_object* v_key_549_; uint8_t v___x_550_; 
v_key_549_ = lean_ctor_get(v___x_548_, 0);
v___x_550_ = l_Lean_instBEqMVarId_beq(v_x_542_, v_key_549_);
return v___x_550_;
}
case 1:
{
lean_object* v_node_551_; size_t v___x_552_; size_t v___x_553_; 
v_node_551_ = lean_ctor_get(v___x_548_, 0);
v___x_552_ = ((size_t)5ULL);
v___x_553_ = lean_usize_shift_right(v_x_541_, v___x_552_);
v_x_540_ = v_node_551_;
v_x_541_ = v___x_553_;
goto _start;
}
case 2:
{
uint8_t v___x_555_; 
v___x_555_ = 0;
return v___x_555_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_556_; uint8_t v___x_557_; size_t v_i_558_; uint8_t v___x_559_; 
v_ks_556_ = lean_ctor_get(v_x_540_, 0);
v___x_557_ = 0;
v_i_558_ = ((size_t)0ULL);
v___x_559_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg(v_ks_556_, v_x_542_, v___x_557_, v_i_558_);
return v___x_559_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg___boxed(lean_object* v_x_560_, lean_object* v_x_561_, lean_object* v_x_562_){
_start:
{
size_t v_x_85260__boxed_563_; uint8_t v_res_564_; lean_object* v_r_565_; 
v_x_85260__boxed_563_ = lean_unbox_usize(v_x_561_);
lean_dec(v_x_561_);
v_res_564_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg(v_x_560_, v_x_85260__boxed_563_, v_x_562_);
lean_dec(v_x_562_);
lean_dec_ref(v_x_560_);
v_r_565_ = lean_box(v_res_564_);
return v_r_565_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg(lean_object* v_x_566_, lean_object* v_x_567_){
_start:
{
uint64_t v___x_568_; size_t v___x_569_; uint8_t v___x_570_; 
v___x_568_ = l_Lean_instHashableMVarId_hash(v_x_567_);
v___x_569_ = lean_uint64_to_usize(v___x_568_);
v___x_570_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg(v_x_566_, v___x_569_, v_x_567_);
return v___x_570_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg___boxed(lean_object* v_x_571_, lean_object* v_x_572_){
_start:
{
uint8_t v_res_573_; lean_object* v_r_574_; 
v_res_573_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg(v_x_571_, v_x_572_);
lean_dec(v_x_572_);
lean_dec_ref(v_x_571_);
v_r_574_ = lean_box(v_res_573_);
return v_r_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(lean_object* v_mvarId_575_, lean_object* v___y_576_){
_start:
{
lean_object* v___x_578_; lean_object* v_mctx_579_; lean_object* v_eAssignment_580_; uint8_t v___x_581_; uint8_t v_tag_582_; lean_object* v___x_583_; 
v___x_578_ = lean_st_ref_get(v___y_576_);
v_mctx_579_ = lean_ctor_get(v___x_578_, 0);
lean_inc_ref(v_mctx_579_);
lean_dec(v___x_578_);
v_eAssignment_580_ = lean_ctor_get(v_mctx_579_, 8);
lean_inc_ref(v_eAssignment_580_);
lean_dec_ref(v_mctx_579_);
v___x_581_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg(v_eAssignment_580_, v_mvarId_575_);
lean_dec_ref(v_eAssignment_580_);
v_tag_582_ = 0;
v___x_583_ = lean_box(v___x_581_);
struct lean_results_1 _res = {v___x_583_, v_tag_582_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg___boxed(lean_object* v_mvarId_584_, lean_object* v___y_585_, lean_object* v___y_586_){
_start:
{
lean_object* v_res_587_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(v_mvarId_584_, v___y_585_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v___y_585_);
lean_dec(v_mvarId_584_);
return v_res_587_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1(void){
_start:
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__0));
v___x_590_ = l_Lean_stringToMessageData(v___x_589_);
return v___x_590_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3(void){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; 
v___x_592_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__2));
v___x_593_ = l_Lean_stringToMessageData(v___x_592_);
return v___x_593_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__4));
v___x_596_ = l_Lean_stringToMessageData(v___x_595_);
return v___x_596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(lean_object* v_as_597_, size_t v_sz_598_, size_t v_i_599_, lean_object* v_b_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_a_607_; uint8_t v___x_612_; 
v___x_612_ = lean_usize_dec_lt(v_i_599_, v_sz_598_);
if (v___x_612_ == 0)
{
uint8_t v_tag_613_; 
v_tag_613_ = 0;
struct lean_results_1 _res = {v_b_600_, v_tag_613_};
return _res;
}
else
{
lean_object* v___x_614_; lean_object* v_a_615_; lean_object* v___y_616_; uint8_t v___y_617_; 
v___x_614_ = lean_box(0);
v_a_615_ = lean_array_uget_borrowed(v_as_597_, v_i_599_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(v_a_615_, v___y_602_);
v___y_616_ = _res.v0;
v___y_617_ = _res.v1;
}
if (v___y_617_ == 0)
{
uint8_t v___x_618_; 
v___x_618_ = lean_unbox(v___y_616_);
lean_dec(v___y_616_);
if (v___x_618_ == 0)
{
lean_object* v___y_619_; uint8_t v___y_620_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
if (v___y_620_ == 0)
{
uint8_t v___x_621_; 
v___x_621_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___y_619_);
if (v___x_621_ == 0)
{
uint8_t v___x_622_; 
v___x_622_ = l_Lean_Expr_isEq(v___y_619_);
if (v___x_622_ == 0)
{
uint8_t v___x_623_; 
v___x_623_ = l_Lean_Expr_isHEq(v___y_619_);
lean_dec(v___y_619_);
if (v___x_623_ == 0)
{
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
lean_object* v___y_624_; uint8_t v___y_625_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_624_ = _res.v0;
v___y_625_ = _res.v1;
}
if (v___y_625_ == 0)
{
lean_object* v___y_626_; uint8_t v___y_627_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_626_ = _res.v0;
v___y_627_ = _res.v1;
}
if (v___y_627_ == 0)
{
lean_dec(v___y_626_);
lean_dec(v___y_624_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
uint8_t v___x_628_; 
v___x_628_ = l_Lean_Exception_isInterrupt(v___y_626_);
if (v___x_628_ == 0)
{
uint8_t v___x_629_; 
lean_inc(v___y_626_);
v___x_629_ = l_Lean_Exception_isRuntime(v___y_626_);
if (v___x_629_ == 0)
{
lean_object* v___y_630_; uint8_t v___y_631_; 
lean_dec(v___y_626_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_624_, v___y_602_, v___y_604_);
v___y_630_ = _res.v0;
v___y_631_ = _res.v1;
}
if (v___y_631_ == 0)
{
lean_object* v___y_632_; uint8_t v___y_633_; 
lean_dec(v___y_630_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
lean_object* v___y_634_; uint8_t v___y_635_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_hrefl(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_634_ = _res.v0;
v___y_635_ = _res.v1;
}
if (v___y_635_ == 0)
{
lean_dec(v___y_634_);
lean_dec(v___y_632_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
uint8_t v___x_636_; 
v___x_636_ = l_Lean_Exception_isInterrupt(v___y_634_);
if (v___x_636_ == 0)
{
uint8_t v___x_637_; 
lean_inc(v___y_634_);
v___x_637_ = l_Lean_Exception_isRuntime(v___y_634_);
if (v___x_637_ == 0)
{
lean_object* v___y_638_; uint8_t v___y_639_; 
lean_dec(v___y_634_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_632_, v___y_602_, v___y_604_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
if (v___y_639_ == 0)
{
lean_object* v___y_640_; uint8_t v___y_641_; 
lean_dec(v___y_638_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_640_ = _res.v0;
v___y_641_ = _res.v1;
}
if (v___y_641_ == 0)
{
lean_object* v_a_643_; lean_object* v___y_657_; uint8_t v___y_658_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_heqOfEq(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
if (v___y_658_ == 0)
{
lean_object* v___y_659_; uint8_t v___y_660_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v___y_657_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_dec(v___y_659_);
lean_dec(v___y_640_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
v_a_643_ = v___y_659_;
goto v___jp_642_;
}
}
else
{
v_a_643_ = v___y_657_;
goto v___jp_642_;
}
v___jp_642_:
{
uint8_t v___x_644_; 
v___x_644_ = l_Lean_Exception_isInterrupt(v_a_643_);
if (v___x_644_ == 0)
{
uint8_t v___x_645_; 
lean_inc_ref(v_a_643_);
v___x_645_ = l_Lean_Exception_isRuntime(v_a_643_);
if (v___x_645_ == 0)
{
lean_object* v___y_646_; uint8_t v___y_647_; 
lean_dec_ref(v_a_643_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_640_, v___y_602_, v___y_604_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___y_653_; uint8_t v___y_654_; 
lean_dec(v___y_646_);
v___x_648_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1);
lean_inc(v_a_615_);
v___x_649_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_649_, 0, v_a_615_);
v___x_650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_648_);
lean_ctor_set(v___x_650_, 1, v___x_649_);
v___x_651_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_652_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_652_, 0, v___x_650_);
lean_ctor_set(v___x_652_, 1, v___x_651_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_652_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_653_ = _res.v0;
v___y_654_ = _res.v1;
}
if (v___y_654_ == 0)
{
lean_dec(v___y_653_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
struct lean_results_1 _res = {v___y_653_, v___y_654_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_646_, v___y_647_};
return _res;
}
}
else
{
uint8_t v_tag_655_; 
lean_dec(v___y_640_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v_a_643_, v_tag_655_};
return _res;
}
}
else
{
uint8_t v_tag_656_; 
lean_dec(v___y_640_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v_a_643_, v_tag_656_};
return _res;
}
}
}
else
{
uint8_t v_tag_661_; 
v_tag_661_ = 1;
struct lean_results_1 _res = {v___y_640_, v_tag_661_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_638_, v___y_639_};
return _res;
}
}
else
{
lean_dec(v___y_632_);
struct lean_results_1 _res = {v___y_634_, v___y_635_};
return _res;
}
}
else
{
lean_dec(v___y_632_);
struct lean_results_1 _res = {v___y_634_, v___y_635_};
return _res;
}
}
}
else
{
uint8_t v_tag_662_; 
v_tag_662_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_662_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_630_, v___y_631_};
return _res;
}
}
else
{
lean_dec(v___y_624_);
struct lean_results_1 _res = {v___y_626_, v___y_627_};
return _res;
}
}
else
{
lean_dec(v___y_624_);
struct lean_results_1 _res = {v___y_626_, v___y_627_};
return _res;
}
}
}
else
{
uint8_t v_tag_663_; 
v_tag_663_ = 1;
struct lean_results_1 _res = {v___y_624_, v_tag_663_};
return _res;
}
}
}
else
{
lean_object* v___y_664_; uint8_t v___y_665_; 
lean_dec(v___y_619_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_664_ = _res.v0;
v___y_665_ = _res.v1;
}
if (v___y_665_ == 0)
{
lean_object* v___y_666_; uint8_t v___y_667_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_666_ = _res.v0;
v___y_667_ = _res.v1;
}
if (v___y_667_ == 0)
{
lean_dec(v___y_666_);
lean_dec(v___y_664_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
uint8_t v___x_668_; 
v___x_668_ = l_Lean_Exception_isInterrupt(v___y_666_);
if (v___x_668_ == 0)
{
uint8_t v___x_669_; 
lean_inc(v___y_666_);
v___x_669_ = l_Lean_Exception_isRuntime(v___y_666_);
if (v___x_669_ == 0)
{
lean_object* v___y_670_; uint8_t v___y_671_; 
lean_dec(v___y_666_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_664_, v___y_602_, v___y_604_);
v___y_670_ = _res.v0;
v___y_671_ = _res.v1;
}
if (v___y_671_ == 0)
{
lean_object* v___y_672_; uint8_t v___y_673_; 
lean_dec(v___y_670_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_672_ = _res.v0;
v___y_673_ = _res.v1;
}
if (v___y_673_ == 0)
{
lean_object* v___y_674_; uint8_t v___y_675_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_refl(v_a_615_, v___x_612_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
lean_dec(v___y_674_);
lean_dec(v___y_672_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = l_Lean_Exception_isInterrupt(v___y_674_);
if (v___x_676_ == 0)
{
uint8_t v___x_677_; 
lean_inc(v___y_674_);
v___x_677_ = l_Lean_Exception_isRuntime(v___y_674_);
if (v___x_677_ == 0)
{
lean_object* v___y_678_; uint8_t v___y_679_; 
lean_dec(v___y_674_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_672_, v___y_602_, v___y_604_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
if (v___y_679_ == 0)
{
lean_object* v___x_680_; lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___y_685_; uint8_t v___y_686_; 
lean_dec(v___y_678_);
v___x_680_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__1);
lean_inc(v_a_615_);
v___x_681_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_681_, 0, v_a_615_);
v___x_682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_682_, 0, v___x_680_);
lean_ctor_set(v___x_682_, 1, v___x_681_);
v___x_683_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_682_);
lean_ctor_set(v___x_684_, 1, v___x_683_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_684_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_685_ = _res.v0;
v___y_686_ = _res.v1;
}
if (v___y_686_ == 0)
{
lean_dec(v___y_685_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
struct lean_results_1 _res = {v___y_685_, v___y_686_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_678_, v___y_679_};
return _res;
}
}
else
{
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_674_, v___y_675_};
return _res;
}
}
else
{
lean_dec(v___y_672_);
struct lean_results_1 _res = {v___y_674_, v___y_675_};
return _res;
}
}
}
else
{
uint8_t v_tag_687_; 
v_tag_687_ = 1;
struct lean_results_1 _res = {v___y_672_, v_tag_687_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_670_, v___y_671_};
return _res;
}
}
else
{
lean_dec(v___y_664_);
struct lean_results_1 _res = {v___y_666_, v___y_667_};
return _res;
}
}
else
{
lean_dec(v___y_664_);
struct lean_results_1 _res = {v___y_666_, v___y_667_};
return _res;
}
}
}
else
{
uint8_t v_tag_688_; 
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_664_, v_tag_688_};
return _res;
}
}
}
else
{
lean_object* v___y_689_; uint8_t v___y_690_; 
lean_dec(v___y_619_);
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_602_, v___y_604_);
v___y_689_ = _res.v0;
v___y_690_ = _res.v1;
}
if (v___y_690_ == 0)
{
lean_object* v___y_691_; uint8_t v___y_692_; 
lean_inc(v_a_615_);
{
struct lean_results_1 _res = l_Lean_MVarId_assumption(v_a_615_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
lean_dec(v___y_691_);
lean_dec(v___y_689_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
uint8_t v___x_693_; 
v___x_693_ = l_Lean_Exception_isInterrupt(v___y_691_);
if (v___x_693_ == 0)
{
uint8_t v___x_694_; 
lean_inc(v___y_691_);
v___x_694_ = l_Lean_Exception_isRuntime(v___y_691_);
if (v___x_694_ == 0)
{
lean_object* v___y_695_; uint8_t v___y_696_; 
lean_dec(v___y_691_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_689_, v___y_602_, v___y_604_);
v___y_695_ = _res.v0;
v___y_696_ = _res.v1;
}
if (v___y_696_ == 0)
{
lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___y_702_; uint8_t v___y_703_; 
lean_dec(v___y_695_);
v___x_697_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__5);
lean_inc(v_a_615_);
v___x_698_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_698_, 0, v_a_615_);
v___x_699_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_699_, 0, v___x_697_);
lean_ctor_set(v___x_699_, 1, v___x_698_);
v___x_700_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_701_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_699_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_701_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_702_ = _res.v0;
v___y_703_ = _res.v1;
}
if (v___y_703_ == 0)
{
lean_dec(v___y_702_);
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
else
{
struct lean_results_1 _res = {v___y_702_, v___y_703_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_695_, v___y_696_};
return _res;
}
}
else
{
lean_dec(v___y_689_);
struct lean_results_1 _res = {v___y_691_, v___y_692_};
return _res;
}
}
else
{
lean_dec(v___y_689_);
struct lean_results_1 _res = {v___y_691_, v___y_692_};
return _res;
}
}
}
else
{
uint8_t v_tag_704_; 
v_tag_704_ = 1;
struct lean_results_1 _res = {v___y_689_, v_tag_704_};
return _res;
}
}
}
else
{
uint8_t v_tag_705_; 
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_619_, v_tag_705_};
return _res;
}
}
else
{
v_a_607_ = v___x_614_;
goto v___jp_606_;
}
}
else
{
uint8_t v_tag_706_; 
v_tag_706_ = 1;
struct lean_results_1 _res = {v___y_616_, v_tag_706_};
return _res;
}
}
v___jp_606_:
{
size_t v___x_608_; size_t v___x_609_; 
v___x_608_ = ((size_t)1ULL);
v___x_609_ = lean_usize_add(v_i_599_, v___x_608_);
v_i_599_ = v___x_609_;
v_b_600_ = v_a_607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___boxed(lean_object* v_as_707_, lean_object* v_sz_708_, lean_object* v_i_709_, lean_object* v_b_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
size_t v_sz_boxed_716_; size_t v_i_boxed_717_; lean_object* v_res_718_; 
v_sz_boxed_716_ = lean_unbox_usize(v_sz_708_);
lean_dec(v_sz_708_);
v_i_boxed_717_ = lean_unbox_usize(v_i_709_);
lean_dec(v_i_709_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(v_as_707_, v_sz_boxed_716_, v_i_boxed_717_, v_b_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_);
v_res_718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_718_, 0, _res.v0);
}
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec_ref(v_as_707_);
return v_res_718_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(lean_object* v_as_719_, size_t v_i_720_, size_t v_stop_721_, lean_object* v_b_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_){
_start:
{
lean_object* v_a_729_; uint8_t v___x_734_; 
v___x_734_ = lean_usize_dec_eq(v_i_720_, v_stop_721_);
if (v___x_734_ == 0)
{
lean_object* v___x_735_; lean_object* v___y_736_; uint8_t v___y_737_; 
v___x_735_ = lean_array_uget_borrowed(v_as_719_, v_i_720_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(v___x_735_, v___y_724_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
uint8_t v___x_738_; 
v___x_738_ = lean_unbox(v___y_736_);
lean_dec(v___y_736_);
if (v___x_738_ == 0)
{
lean_object* v___x_739_; 
lean_inc(v___x_735_);
v___x_739_ = lean_array_push(v_b_722_, v___x_735_);
v_a_729_ = v___x_739_;
goto v___jp_728_;
}
else
{
v_a_729_ = v_b_722_;
goto v___jp_728_;
}
}
else
{
uint8_t v_tag_740_; 
lean_dec_ref(v_b_722_);
v_tag_740_ = 1;
struct lean_results_1 _res = {v___y_736_, v_tag_740_};
return _res;
}
}
else
{
uint8_t v_tag_741_; 
v_tag_741_ = 0;
struct lean_results_1 _res = {v_b_722_, v_tag_741_};
return _res;
}
v___jp_728_:
{
size_t v___x_730_; size_t v___x_731_; 
v___x_730_ = ((size_t)1ULL);
v___x_731_ = lean_usize_add(v_i_720_, v___x_730_);
v_i_720_ = v___x_731_;
v_b_722_ = v_a_729_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9___boxed(lean_object* v_as_742_, lean_object* v_i_743_, lean_object* v_stop_744_, lean_object* v_b_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
size_t v_i_boxed_751_; size_t v_stop_boxed_752_; lean_object* v_res_753_; 
v_i_boxed_751_ = lean_unbox_usize(v_i_743_);
lean_dec(v_i_743_);
v_stop_boxed_752_ = lean_unbox_usize(v_stop_744_);
lean_dec(v_stop_744_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(v_as_742_, v_i_boxed_751_, v_stop_boxed_752_, v_b_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec_ref(v_as_742_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(size_t v_sz_754_, size_t v_i_755_, lean_object* v_bs_756_){
_start:
{
uint8_t v___x_757_; 
v___x_757_ = lean_usize_dec_lt(v_i_755_, v_sz_754_);
if (v___x_757_ == 0)
{
return v_bs_756_;
}
else
{
lean_object* v_v_758_; lean_object* v___x_759_; lean_object* v_bs_x27_760_; lean_object* v___x_761_; size_t v___x_762_; size_t v___x_763_; lean_object* v___x_764_; 
v_v_758_ = lean_array_uget(v_bs_756_, v_i_755_);
v___x_759_ = lean_unsigned_to_nat(0u);
v_bs_x27_760_ = lean_array_uset(v_bs_756_, v_i_755_, v___x_759_);
v___x_761_ = l_Lean_Expr_mvarId_x21(v_v_758_);
lean_dec(v_v_758_);
v___x_762_ = ((size_t)1ULL);
v___x_763_ = lean_usize_add(v_i_755_, v___x_762_);
v___x_764_ = lean_array_uset(v_bs_x27_760_, v_i_755_, v___x_761_);
v_i_755_ = v___x_763_;
v_bs_756_ = v___x_764_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4___boxed(lean_object* v_sz_766_, lean_object* v_i_767_, lean_object* v_bs_768_){
_start:
{
size_t v_sz_boxed_769_; size_t v_i_boxed_770_; lean_object* v_res_771_; 
v_sz_boxed_769_ = lean_unbox_usize(v_sz_766_);
lean_dec(v_sz_766_);
v_i_boxed_770_ = lean_unbox_usize(v_i_767_);
lean_dec(v_i_767_);
v_res_771_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(v_sz_boxed_769_, v_i_boxed_770_, v_bs_768_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
if (!lean_is_scalar(v_a_772_))
{
lean_object* v_head_775_; lean_object* v_tail_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_785_; 
v_head_775_ = lean_ctor_get(v_a_772_, 0);
v_tail_776_ = lean_ctor_get(v_a_772_, 1);
v_isSharedCheck_785_ = !lean_is_exclusive(v_a_772_);
if (v_isSharedCheck_785_ == 0)
{
v___x_778_ = v_a_772_;
v_isShared_779_ = v_isSharedCheck_785_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_tail_776_);
lean_inc(v_head_775_);
lean_dec(v_a_772_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_785_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v___x_780_; lean_object* v___x_782_; 
v___x_780_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_780_, 0, v_head_775_);
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v_a_773_);
lean_ctor_set(v___x_778_, 0, v___x_780_);
v___x_782_ = v___x_778_;
goto v_reusejp_781_;
}
else
{
lean_object* v_reuseFailAlloc_784_; 
v_reuseFailAlloc_784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_784_, 0, v___x_780_);
lean_ctor_set(v_reuseFailAlloc_784_, 1, v_a_773_);
v___x_782_ = v_reuseFailAlloc_784_;
goto v_reusejp_781_;
}
v_reusejp_781_:
{
v_a_772_ = v_tail_776_;
v_a_773_ = v___x_782_;
goto _start;
}
}
}
else
{
lean_object* v___x_774_; 
v___x_774_ = l_List_reverse___redArg(v_a_773_);
return v___x_774_;
}
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__1(void){
_start:
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__0));
v___x_788_ = l_Lean_stringToMessageData(v___x_787_);
return v___x_788_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__3(void){
_start:
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__2));
v___x_791_ = l_Lean_stringToMessageData(v___x_790_);
return v___x_791_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__5(void){
_start:
{
lean_object* v___x_793_; lean_object* v___x_794_; 
v___x_793_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__4));
v___x_794_ = l_Lean_stringToMessageData(v___x_793_);
return v___x_794_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__7(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__6));
v___x_797_ = l_Lean_stringToMessageData(v___x_796_);
return v___x_797_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__9(void){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__8));
v___x_800_ = l_Lean_stringToMessageData(v___x_799_);
return v___x_800_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__12(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__11));
v___x_805_ = l_Lean_stringToMessageData(v___x_804_);
return v___x_805_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__14(void){
_start:
{
lean_object* v___x_807_; lean_object* v___x_808_; 
v___x_807_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__13));
v___x_808_ = l_Lean_stringToMessageData(v___x_807_);
return v___x_808_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__16(void){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__15));
v___x_811_ = l_Lean_stringToMessageData(v___x_810_);
return v___x_811_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__22(void){
_start:
{
lean_object* v___x_819_; lean_object* v___x_820_; 
v___x_819_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__21));
v___x_820_ = l_Lean_stringToMessageData(v___x_819_);
return v___x_820_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___lam__2___closed__24(void){
_start:
{
lean_object* v___x_822_; lean_object* v___x_823_; 
v___x_822_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__23));
v___x_823_ = l_Lean_stringToMessageData(v___x_822_);
return v___x_823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__2(uint8_t v___x_824_, lean_object* v___x_825_, lean_object* v_fst_826_, lean_object* v___x_827_, lean_object* v_e_828_, uint8_t v___x_829_, lean_object* v_snd_830_, lean_object* v_____r_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v___y_838_; lean_object* v_proof_839_; lean_object* v___x_843_; lean_object* v___y_845_; uint8_t v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; uint8_t v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v_a_881_; size_t v_sz_898_; size_t v___x_899_; lean_object* v___x_900_; lean_object* v___y_902_; uint8_t v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; uint8_t v_fst_922_; lean_object* v_fst_923_; lean_object* v_snd_924_; lean_object* v___x_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v___x_843_ = l_Lean_mkAppN(v___x_825_, v_fst_826_);
v_sz_898_ = lean_array_size(v_fst_826_);
v___x_899_ = ((size_t)0ULL);
v___x_900_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(v_sz_898_, v___x_899_, v_fst_826_);
v___x_945_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__18));
v___x_946_ = lean_unsigned_to_nat(4u);
v___x_947_ = l_Lean_Expr_isAppOfArity(v_snd_830_, v___x_945_, v___x_946_);
if (v___x_947_ == 0)
{
lean_object* v___x_948_; lean_object* v___x_949_; uint8_t v___x_950_; 
v___x_948_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__20));
v___x_949_ = lean_unsigned_to_nat(3u);
v___x_950_ = l_Lean_Expr_isAppOfArity(v_snd_830_, v___x_948_, v___x_949_);
if (v___x_950_ == 0)
{
lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___y_956_; uint8_t v___y_957_; uint8_t v_tag_958_; 
lean_dec_ref(v___x_900_);
lean_dec_ref(v___x_843_);
lean_dec_ref(v_e_828_);
v___x_951_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__22, &l_Lean_Meta_rwMatcher___lam__2___closed__22_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__22);
v___x_952_ = l_Lean_MessageData_ofConstName(v___x_827_, v___x_829_);
v___x_953_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_953_, 0, v___x_951_);
lean_ctor_set(v___x_953_, 1, v___x_952_);
v___x_954_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__24, &l_Lean_Meta_rwMatcher___lam__2___closed__24_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__24);
v___x_955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_953_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_955_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v___y_956_ = _res.v0;
v___y_957_ = _res.v1;
}
v_tag_958_ = 1;
struct lean_results_1 _res = {v___y_956_, v_tag_958_};
return _res;
}
else
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = l_Lean_Expr_appFn_x21(v_snd_830_);
v___x_960_ = l_Lean_Expr_appArg_x21(v___x_959_);
lean_dec_ref(v___x_959_);
v___x_961_ = l_Lean_Expr_appArg_x21(v_snd_830_);
v_fst_922_ = v___x_829_;
v_fst_923_ = v___x_960_;
v_snd_924_ = v___x_961_;
goto v___jp_921_;
}
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; 
v___x_962_ = l_Lean_Expr_appFn_x21(v_snd_830_);
v___x_963_ = l_Lean_Expr_appFn_x21(v___x_962_);
lean_dec_ref(v___x_962_);
v___x_964_ = l_Lean_Expr_appArg_x21(v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = l_Lean_Expr_appArg_x21(v_snd_830_);
v_fst_922_ = v___x_824_;
v_fst_923_ = v___x_964_;
v_snd_924_ = v___x_965_;
goto v___jp_921_;
}
v___jp_837_:
{
lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v_tag_842_; 
v___x_840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_840_, 0, v_proof_839_);
v___x_841_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_841_, 0, v___y_838_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*2, v___x_824_);
v_tag_842_ = 0;
struct lean_results_1 _res = {v___x_841_, v_tag_842_};
return _res;
}
v___jp_844_:
{
lean_object* v___y_851_; uint8_t v___y_852_; lean_object* v___y_853_; uint8_t v___y_854_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___y_845_, v___y_848_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___x_843_, v___y_848_);
v___y_853_ = _res.v0;
v___y_854_ = _res.v1;
}
if (v___y_846_ == 0)
{
v___y_838_ = v___y_851_;
v_proof_839_ = v___y_853_;
goto v___jp_837_;
}
else
{
lean_object* v___y_855_; uint8_t v___y_856_; 
lean_inc(v___y_853_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_853_, v___x_824_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v___y_855_ = _res.v0;
v___y_856_ = _res.v1;
}
if (v___y_856_ == 0)
{
lean_dec(v___y_853_);
v___y_838_ = v___y_851_;
v_proof_839_ = v___y_855_;
goto v___jp_837_;
}
else
{
uint8_t v___x_857_; 
lean_dec(v___y_851_);
v___x_857_ = l_Lean_Exception_isInterrupt(v___y_855_);
if (v___x_857_ == 0)
{
uint8_t v___x_858_; 
lean_inc(v___y_855_);
v___x_858_ = l_Lean_Exception_isRuntime(v___y_855_);
if (v___x_858_ == 0)
{
lean_object* v___x_859_; lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___y_869_; uint8_t v___y_870_; uint8_t v_tag_871_; 
v___x_859_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__1, &l_Lean_Meta_rwMatcher___lam__2___closed__1_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__1);
v___x_860_ = l_Lean_MessageData_ofExpr(v___y_853_);
v___x_861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_861_, 0, v___x_859_);
lean_ctor_set(v___x_861_, 1, v___x_860_);
v___x_862_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__3, &l_Lean_Meta_rwMatcher___lam__2___closed__3_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__3);
v___x_863_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_863_, 0, v___x_861_);
lean_ctor_set(v___x_863_, 1, v___x_862_);
v___x_864_ = l_Lean_Exception_toMessageData(v___y_855_);
lean_dec(v___y_855_);
v___x_865_ = l_Lean_indentD(v___x_864_);
v___x_866_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_863_);
lean_ctor_set(v___x_866_, 1, v___x_865_);
v___x_867_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__5, &l_Lean_Meta_rwMatcher___lam__2___closed__5_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__5);
v___x_868_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_868_, 0, v___x_866_);
lean_ctor_set(v___x_868_, 1, v___x_867_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_868_, v___y_847_, v___y_848_, v___y_849_, v___y_850_);
v___y_869_ = _res.v0;
v___y_870_ = _res.v1;
}
v_tag_871_ = 1;
struct lean_results_1 _res = {v___y_869_, v_tag_871_};
return _res;
}
else
{
uint8_t v_tag_872_; 
lean_dec(v___y_853_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___y_855_, v_tag_872_};
return _res;
}
}
else
{
uint8_t v_tag_873_; 
lean_dec(v___y_853_);
v_tag_873_ = 1;
struct lean_results_1 _res = {v___y_855_, v_tag_873_};
return _res;
}
}
}
}
v___jp_874_:
{
lean_object* v___x_882_; lean_object* v___x_883_; uint8_t v___x_884_; 
v___x_882_ = lean_array_get_size(v_a_881_);
v___x_883_ = lean_unsigned_to_nat(0u);
v___x_884_ = lean_nat_dec_eq(v___x_882_, v___x_883_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___y_895_; uint8_t v___y_896_; uint8_t v_tag_897_; 
lean_dec_ref(v___y_876_);
lean_dec_ref(v___x_843_);
v___x_885_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__7, &l_Lean_Meta_rwMatcher___lam__2___closed__7_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__7);
v___x_886_ = l_Lean_MessageData_ofConstName(v___x_827_, v___x_884_);
v___x_887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_885_);
lean_ctor_set(v___x_887_, 1, v___x_886_);
v___x_888_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__9, &l_Lean_Meta_rwMatcher___lam__2___closed__9_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__9);
v___x_889_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_887_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
v___x_890_ = lean_array_to_list(v_a_881_);
v___x_891_ = lean_box(0);
v___x_892_ = l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(v___x_890_, v___x_891_);
v___x_893_ = l_Lean_MessageData_ofList(v___x_892_);
v___x_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_889_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_894_, v___y_879_, v___y_877_, v___y_880_, v___y_875_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_895_, v_tag_897_};
return _res;
}
else
{
lean_dec_ref(v_a_881_);
lean_dec(v___x_827_);
v___y_845_ = v___y_876_;
v___y_846_ = v___y_878_;
v___y_847_ = v___y_879_;
v___y_848_ = v___y_877_;
v___y_849_ = v___y_880_;
v___y_850_ = v___y_875_;
goto v___jp_844_;
}
}
v___jp_901_:
{
lean_object* v___x_908_; size_t v_sz_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
v___x_908_ = lean_box(0);
v_sz_909_ = lean_array_size(v___x_900_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(v___x_900_, v_sz_909_, v___x_899_, v___x_908_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
lean_dec(v___y_910_);
v___x_912_ = lean_unsigned_to_nat(0u);
v___x_913_ = lean_array_get_size(v___x_900_);
v___x_914_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__10));
v___x_915_ = lean_nat_dec_lt(v___x_912_, v___x_913_);
if (v___x_915_ == 0)
{
lean_dec_ref(v___x_900_);
v___y_875_ = v___y_907_;
v___y_876_ = v___y_902_;
v___y_877_ = v___y_905_;
v___y_878_ = v___y_903_;
v___y_879_ = v___y_904_;
v___y_880_ = v___y_906_;
v_a_881_ = v___x_914_;
goto v___jp_874_;
}
else
{
size_t v___x_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v___x_916_ = lean_usize_of_nat(v___x_913_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(v___x_900_, v___x_899_, v___x_916_, v___x_914_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
lean_dec_ref(v___x_900_);
if (v___y_918_ == 0)
{
v___y_875_ = v___y_907_;
v___y_876_ = v___y_902_;
v___y_877_ = v___y_905_;
v___y_878_ = v___y_903_;
v___y_879_ = v___y_904_;
v___y_880_ = v___y_906_;
v_a_881_ = v___y_917_;
goto v___jp_874_;
}
else
{
uint8_t v_tag_919_; 
lean_dec_ref(v___y_902_);
lean_dec_ref(v___x_843_);
lean_dec(v___x_827_);
v_tag_919_ = 1;
struct lean_results_1 _res = {v___y_917_, v_tag_919_};
return _res;
}
}
}
else
{
uint8_t v_tag_920_; 
lean_dec_ref(v___y_902_);
lean_dec_ref(v___x_900_);
lean_dec_ref(v___x_843_);
lean_dec(v___x_827_);
v_tag_920_ = 1;
struct lean_results_1 _res = {v___y_910_, v_tag_920_};
return _res;
}
}
v___jp_921_:
{
lean_object* v___y_925_; uint8_t v___y_926_; 
lean_inc_ref(v_fst_923_);
lean_inc_ref(v_e_828_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_828_, v_fst_923_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v___y_925_ = _res.v0;
v___y_926_ = _res.v1;
}
if (v___y_926_ == 0)
{
uint8_t v___x_927_; 
v___x_927_ = lean_unbox(v___y_925_);
lean_dec(v___y_925_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___y_941_; uint8_t v___y_942_; uint8_t v_tag_943_; 
lean_dec_ref(v_snd_924_);
lean_dec_ref(v___x_900_);
lean_dec_ref(v___x_843_);
v___x_928_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__12, &l_Lean_Meta_rwMatcher___lam__2___closed__12_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__12);
v___x_929_ = l_Lean_MessageData_ofExpr(v_fst_923_);
v___x_930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_930_, 0, v___x_928_);
lean_ctor_set(v___x_930_, 1, v___x_929_);
v___x_931_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__14, &l_Lean_Meta_rwMatcher___lam__2___closed__14_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__14);
v___x_932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_930_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v___x_933_ = l_Lean_MessageData_ofConstName(v___x_827_, v___x_829_);
v___x_934_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_932_);
lean_ctor_set(v___x_934_, 1, v___x_933_);
v___x_935_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__16, &l_Lean_Meta_rwMatcher___lam__2___closed__16_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__16);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_934_);
lean_ctor_set(v___x_936_, 1, v___x_935_);
v___x_937_ = l_Lean_MessageData_ofExpr(v_e_828_);
v___x_938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_936_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_940_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_938_);
lean_ctor_set(v___x_940_, 1, v___x_939_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_940_, v___y_832_, v___y_833_, v___y_834_, v___y_835_);
v___y_941_ = _res.v0;
v___y_942_ = _res.v1;
}
v_tag_943_ = 1;
struct lean_results_1 _res = {v___y_941_, v_tag_943_};
return _res;
}
else
{
lean_dec_ref(v_fst_923_);
lean_dec_ref(v_e_828_);
v___y_902_ = v_snd_924_;
v___y_903_ = v_fst_922_;
v___y_904_ = v___y_832_;
v___y_905_ = v___y_833_;
v___y_906_ = v___y_834_;
v___y_907_ = v___y_835_;
goto v___jp_901_;
}
}
else
{
uint8_t v_tag_944_; 
lean_dec_ref(v_snd_924_);
lean_dec_ref(v_fst_923_);
lean_dec_ref(v___x_900_);
lean_dec_ref(v___x_843_);
lean_dec_ref(v_e_828_);
lean_dec(v___x_827_);
v_tag_944_ = 1;
struct lean_results_1 _res = {v___y_925_, v_tag_944_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__2___boxed(lean_object* v___x_966_, lean_object* v___x_967_, lean_object* v_fst_968_, lean_object* v___x_969_, lean_object* v_e_970_, lean_object* v___x_971_, lean_object* v_snd_972_, lean_object* v_____r_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_){
_start:
{
uint8_t v___x_85839__boxed_979_; uint8_t v___x_85843__boxed_980_; lean_object* v_res_981_; 
v___x_85839__boxed_979_ = lean_unbox(v___x_966_);
v___x_85843__boxed_980_ = lean_unbox(v___x_971_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__2(v___x_85839__boxed_979_, v___x_967_, v_fst_968_, v___x_969_, v_e_970_, v___x_85843__boxed_980_, v_snd_972_, v_____r_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec_ref(v_snd_972_);
return v_res_981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__3(uint8_t v___x_982_, lean_object* v___x_983_, lean_object* v_fst_984_, lean_object* v___x_985_, lean_object* v_e_986_, uint8_t v___x_987_, lean_object* v_snd_988_, lean_object* v_____r_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_){
_start:
{
lean_object* v___y_996_; lean_object* v_proof_997_; lean_object* v___x_1001_; uint8_t v___y_1003_; lean_object* v___y_1004_; lean_object* v___y_1005_; lean_object* v___y_1006_; lean_object* v___y_1007_; lean_object* v___y_1008_; uint8_t v___y_1033_; lean_object* v___y_1034_; lean_object* v___y_1035_; lean_object* v___y_1036_; lean_object* v___y_1037_; lean_object* v___y_1038_; lean_object* v_a_1039_; size_t v_sz_1056_; size_t v___x_1057_; lean_object* v___x_1058_; uint8_t v___y_1060_; lean_object* v___y_1061_; lean_object* v___y_1062_; lean_object* v___y_1063_; lean_object* v___y_1064_; lean_object* v___y_1065_; uint8_t v_fst_1080_; lean_object* v_fst_1081_; lean_object* v_snd_1082_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v___x_1001_ = l_Lean_mkAppN(v___x_983_, v_fst_984_);
v_sz_1056_ = lean_array_size(v_fst_984_);
v___x_1057_ = ((size_t)0ULL);
v___x_1058_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(v_sz_1056_, v___x_1057_, v_fst_984_);
v___x_1103_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__18));
v___x_1104_ = lean_unsigned_to_nat(4u);
v___x_1105_ = l_Lean_Expr_isAppOfArity(v_snd_988_, v___x_1103_, v___x_1104_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1106_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__20));
v___x_1107_ = lean_unsigned_to_nat(3u);
v___x_1108_ = l_Lean_Expr_isAppOfArity(v_snd_988_, v___x_1106_, v___x_1107_);
if (v___x_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___y_1114_; uint8_t v___y_1115_; uint8_t v_tag_1116_; 
lean_dec_ref(v___x_1058_);
lean_dec_ref(v___x_1001_);
lean_dec_ref(v_e_986_);
v___x_1109_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__22, &l_Lean_Meta_rwMatcher___lam__2___closed__22_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__22);
v___x_1110_ = l_Lean_MessageData_ofConstName(v___x_985_, v___x_987_);
v___x_1111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__24, &l_Lean_Meta_rwMatcher___lam__2___closed__24_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__24);
v___x_1113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1113_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1114_ = _res.v0;
v___y_1115_ = _res.v1;
}
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___y_1114_, v_tag_1116_};
return _res;
}
else
{
lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1117_ = l_Lean_Expr_appFn_x21(v_snd_988_);
v___x_1118_ = l_Lean_Expr_appArg_x21(v___x_1117_);
lean_dec_ref(v___x_1117_);
v___x_1119_ = l_Lean_Expr_appArg_x21(v_snd_988_);
v_fst_1080_ = v___x_987_;
v_fst_1081_ = v___x_1118_;
v_snd_1082_ = v___x_1119_;
goto v___jp_1079_;
}
}
else
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1120_ = l_Lean_Expr_appFn_x21(v_snd_988_);
v___x_1121_ = l_Lean_Expr_appFn_x21(v___x_1120_);
lean_dec_ref(v___x_1120_);
v___x_1122_ = l_Lean_Expr_appArg_x21(v___x_1121_);
lean_dec_ref(v___x_1121_);
v___x_1123_ = l_Lean_Expr_appArg_x21(v_snd_988_);
v_fst_1080_ = v___x_982_;
v_fst_1081_ = v___x_1122_;
v_snd_1082_ = v___x_1123_;
goto v___jp_1079_;
}
v___jp_995_:
{
lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v_tag_1000_; 
v___x_998_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_998_, 0, v_proof_997_);
v___x_999_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_999_, 0, v___y_996_);
lean_ctor_set(v___x_999_, 1, v___x_998_);
lean_ctor_set_uint8(v___x_999_, sizeof(void*)*2, v___x_982_);
v_tag_1000_ = 0;
struct lean_results_1 _res = {v___x_999_, v_tag_1000_};
return _res;
}
v___jp_1002_:
{
lean_object* v___y_1009_; uint8_t v___y_1010_; lean_object* v___y_1011_; uint8_t v___y_1012_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___y_1004_, v___y_1006_);
v___y_1009_ = _res.v0;
v___y_1010_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___x_1001_, v___y_1006_);
v___y_1011_ = _res.v0;
v___y_1012_ = _res.v1;
}
if (v___y_1003_ == 0)
{
v___y_996_ = v___y_1009_;
v_proof_997_ = v___y_1011_;
goto v___jp_995_;
}
else
{
lean_object* v___y_1013_; uint8_t v___y_1014_; 
lean_inc(v___y_1011_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1011_, v___x_982_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
lean_dec(v___y_1011_);
v___y_996_ = v___y_1009_;
v_proof_997_ = v___y_1013_;
goto v___jp_995_;
}
else
{
uint8_t v___x_1015_; 
lean_dec(v___y_1009_);
v___x_1015_ = l_Lean_Exception_isInterrupt(v___y_1013_);
if (v___x_1015_ == 0)
{
uint8_t v___x_1016_; 
lean_inc(v___y_1013_);
v___x_1016_ = l_Lean_Exception_isRuntime(v___y_1013_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; uint8_t v_tag_1029_; 
v___x_1017_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__1, &l_Lean_Meta_rwMatcher___lam__2___closed__1_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__1);
v___x_1018_ = l_Lean_MessageData_ofExpr(v___y_1011_);
v___x_1019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1017_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__3, &l_Lean_Meta_rwMatcher___lam__2___closed__3_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__3);
v___x_1021_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1019_);
lean_ctor_set(v___x_1021_, 1, v___x_1020_);
v___x_1022_ = l_Lean_Exception_toMessageData(v___y_1013_);
lean_dec(v___y_1013_);
v___x_1023_ = l_Lean_indentD(v___x_1022_);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1021_);
lean_ctor_set(v___x_1024_, 1, v___x_1023_);
v___x_1025_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__5, &l_Lean_Meta_rwMatcher___lam__2___closed__5_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__5);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1026_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
v_tag_1029_ = 1;
struct lean_results_1 _res = {v___y_1027_, v_tag_1029_};
return _res;
}
else
{
uint8_t v_tag_1030_; 
lean_dec(v___y_1011_);
v_tag_1030_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1030_};
return _res;
}
}
else
{
uint8_t v_tag_1031_; 
lean_dec(v___y_1011_);
v_tag_1031_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1031_};
return _res;
}
}
}
}
v___jp_1032_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1040_ = lean_array_get_size(v_a_1039_);
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_nat_dec_eq(v___x_1040_, v___x_1041_);
if (v___x_1042_ == 0)
{
lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___y_1053_; uint8_t v___y_1054_; uint8_t v_tag_1055_; 
lean_dec_ref(v___y_1036_);
lean_dec_ref(v___x_1001_);
v___x_1043_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__7, &l_Lean_Meta_rwMatcher___lam__2___closed__7_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__7);
v___x_1044_ = l_Lean_MessageData_ofConstName(v___x_985_, v___x_1042_);
v___x_1045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1045_, 0, v___x_1043_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__9, &l_Lean_Meta_rwMatcher___lam__2___closed__9_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__9);
v___x_1047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1045_);
lean_ctor_set(v___x_1047_, 1, v___x_1046_);
v___x_1048_ = lean_array_to_list(v_a_1039_);
v___x_1049_ = lean_box(0);
v___x_1050_ = l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(v___x_1048_, v___x_1049_);
v___x_1051_ = l_Lean_MessageData_ofList(v___x_1050_);
v___x_1052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1047_);
lean_ctor_set(v___x_1052_, 1, v___x_1051_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1052_, v___y_1034_, v___y_1035_, v___y_1038_, v___y_1037_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1053_, v_tag_1055_};
return _res;
}
else
{
lean_dec_ref(v_a_1039_);
lean_dec(v___x_985_);
v___y_1003_ = v___y_1033_;
v___y_1004_ = v___y_1036_;
v___y_1005_ = v___y_1034_;
v___y_1006_ = v___y_1035_;
v___y_1007_ = v___y_1038_;
v___y_1008_ = v___y_1037_;
goto v___jp_1002_;
}
}
v___jp_1059_:
{
lean_object* v___x_1066_; size_t v_sz_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; 
v___x_1066_ = lean_box(0);
v_sz_1067_ = lean_array_size(v___x_1058_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(v___x_1058_, v_sz_1067_, v___x_1057_, v___x_1066_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
if (v___y_1069_ == 0)
{
lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; uint8_t v___x_1073_; 
lean_dec(v___y_1068_);
v___x_1070_ = lean_unsigned_to_nat(0u);
v___x_1071_ = lean_array_get_size(v___x_1058_);
v___x_1072_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__10));
v___x_1073_ = lean_nat_dec_lt(v___x_1070_, v___x_1071_);
if (v___x_1073_ == 0)
{
lean_dec_ref(v___x_1058_);
v___y_1033_ = v___y_1060_;
v___y_1034_ = v___y_1062_;
v___y_1035_ = v___y_1063_;
v___y_1036_ = v___y_1061_;
v___y_1037_ = v___y_1065_;
v___y_1038_ = v___y_1064_;
v_a_1039_ = v___x_1072_;
goto v___jp_1032_;
}
else
{
size_t v___x_1074_; lean_object* v___y_1075_; uint8_t v___y_1076_; 
v___x_1074_ = lean_usize_of_nat(v___x_1071_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(v___x_1058_, v___x_1057_, v___x_1074_, v___x_1072_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
v___y_1075_ = _res.v0;
v___y_1076_ = _res.v1;
}
lean_dec_ref(v___x_1058_);
if (v___y_1076_ == 0)
{
v___y_1033_ = v___y_1060_;
v___y_1034_ = v___y_1062_;
v___y_1035_ = v___y_1063_;
v___y_1036_ = v___y_1061_;
v___y_1037_ = v___y_1065_;
v___y_1038_ = v___y_1064_;
v_a_1039_ = v___y_1075_;
goto v___jp_1032_;
}
else
{
uint8_t v_tag_1077_; 
lean_dec_ref(v___y_1061_);
lean_dec_ref(v___x_1001_);
lean_dec(v___x_985_);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v___y_1075_, v_tag_1077_};
return _res;
}
}
}
else
{
uint8_t v_tag_1078_; 
lean_dec_ref(v___y_1061_);
lean_dec_ref(v___x_1058_);
lean_dec_ref(v___x_1001_);
lean_dec(v___x_985_);
v_tag_1078_ = 1;
struct lean_results_1 _res = {v___y_1068_, v_tag_1078_};
return _res;
}
}
v___jp_1079_:
{
lean_object* v___y_1083_; uint8_t v___y_1084_; 
lean_inc_ref(v_fst_1081_);
lean_inc_ref(v_e_986_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_986_, v_fst_1081_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
if (v___y_1084_ == 0)
{
uint8_t v___x_1085_; 
v___x_1085_ = lean_unbox(v___y_1083_);
lean_dec(v___y_1083_);
if (v___x_1085_ == 0)
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___y_1099_; uint8_t v___y_1100_; uint8_t v_tag_1101_; 
lean_dec_ref(v_snd_1082_);
lean_dec_ref(v___x_1058_);
lean_dec_ref(v___x_1001_);
v___x_1086_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__12, &l_Lean_Meta_rwMatcher___lam__2___closed__12_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__12);
v___x_1087_ = l_Lean_MessageData_ofExpr(v_fst_1081_);
v___x_1088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1086_);
lean_ctor_set(v___x_1088_, 1, v___x_1087_);
v___x_1089_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__14, &l_Lean_Meta_rwMatcher___lam__2___closed__14_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__14);
v___x_1090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1088_);
lean_ctor_set(v___x_1090_, 1, v___x_1089_);
v___x_1091_ = l_Lean_MessageData_ofConstName(v___x_985_, v___x_987_);
v___x_1092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1090_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v___x_1093_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__16, &l_Lean_Meta_rwMatcher___lam__2___closed__16_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__16);
v___x_1094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1094_, 0, v___x_1092_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
v___x_1095_ = l_Lean_MessageData_ofExpr(v_e_986_);
v___x_1096_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1094_);
lean_ctor_set(v___x_1096_, 1, v___x_1095_);
v___x_1097_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_1098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1098_, 0, v___x_1096_);
lean_ctor_set(v___x_1098_, 1, v___x_1097_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1098_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
v___y_1099_ = _res.v0;
v___y_1100_ = _res.v1;
}
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1099_, v_tag_1101_};
return _res;
}
else
{
lean_dec_ref(v_fst_1081_);
lean_dec_ref(v_e_986_);
v___y_1060_ = v_fst_1080_;
v___y_1061_ = v_snd_1082_;
v___y_1062_ = v___y_990_;
v___y_1063_ = v___y_991_;
v___y_1064_ = v___y_992_;
v___y_1065_ = v___y_993_;
goto v___jp_1059_;
}
}
else
{
uint8_t v_tag_1102_; 
lean_dec_ref(v_snd_1082_);
lean_dec_ref(v_fst_1081_);
lean_dec_ref(v___x_1058_);
lean_dec_ref(v___x_1001_);
lean_dec_ref(v_e_986_);
lean_dec(v___x_985_);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1083_, v_tag_1102_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__3___boxed(lean_object* v___x_1124_, lean_object* v___x_1125_, lean_object* v_fst_1126_, lean_object* v___x_1127_, lean_object* v_e_1128_, lean_object* v___x_1129_, lean_object* v_snd_1130_, lean_object* v_____r_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
uint8_t v___x_86236__boxed_1137_; uint8_t v___x_86240__boxed_1138_; lean_object* v_res_1139_; 
v___x_86236__boxed_1137_ = lean_unbox(v___x_1124_);
v___x_86240__boxed_1138_ = lean_unbox(v___x_1129_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__3(v___x_86236__boxed_1137_, v___x_1125_, v_fst_1126_, v___x_1127_, v_e_1128_, v___x_86240__boxed_1138_, v_snd_1130_, v_____r_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
v_res_1139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1139_, 0, _res.v0);
}
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec_ref(v_snd_1130_);
return v_res_1139_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher___lam__4(uint8_t v___x_1140_, lean_object* v___x_1141_, lean_object* v_fst_1142_, lean_object* v___x_1143_, lean_object* v_e_1144_, uint8_t v___x_1145_, lean_object* v_snd_1146_, lean_object* v_____r_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v___y_1154_; lean_object* v_proof_1155_; lean_object* v___x_1159_; uint8_t v___y_1161_; lean_object* v___y_1162_; lean_object* v___y_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1191_; uint8_t v___y_1192_; lean_object* v___y_1193_; lean_object* v___y_1194_; lean_object* v___y_1195_; lean_object* v___y_1196_; lean_object* v_a_1197_; size_t v_sz_1214_; size_t v___x_1215_; lean_object* v___x_1216_; uint8_t v___y_1218_; lean_object* v___y_1219_; lean_object* v___y_1220_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; uint8_t v_fst_1238_; lean_object* v_fst_1239_; lean_object* v_snd_1240_; lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v___x_1263_; 
v___x_1159_ = l_Lean_mkAppN(v___x_1141_, v_fst_1142_);
v_sz_1214_ = lean_array_size(v_fst_1142_);
v___x_1215_ = ((size_t)0ULL);
v___x_1216_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(v_sz_1214_, v___x_1215_, v_fst_1142_);
v___x_1261_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__18));
v___x_1262_ = lean_unsigned_to_nat(4u);
v___x_1263_ = l_Lean_Expr_isAppOfArity(v_snd_1146_, v___x_1261_, v___x_1262_);
if (v___x_1263_ == 0)
{
lean_object* v___x_1264_; lean_object* v___x_1265_; uint8_t v___x_1266_; 
v___x_1264_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__20));
v___x_1265_ = lean_unsigned_to_nat(3u);
v___x_1266_ = l_Lean_Expr_isAppOfArity(v_snd_1146_, v___x_1264_, v___x_1265_);
if (v___x_1266_ == 0)
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___y_1272_; uint8_t v___y_1273_; uint8_t v_tag_1274_; 
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_e_1144_);
v___x_1267_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__22, &l_Lean_Meta_rwMatcher___lam__2___closed__22_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__22);
v___x_1268_ = l_Lean_MessageData_ofConstName(v___x_1143_, v___x_1145_);
v___x_1269_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1267_);
lean_ctor_set(v___x_1269_, 1, v___x_1268_);
v___x_1270_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__24, &l_Lean_Meta_rwMatcher___lam__2___closed__24_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__24);
v___x_1271_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1269_);
lean_ctor_set(v___x_1271_, 1, v___x_1270_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1271_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
v_tag_1274_ = 1;
struct lean_results_1 _res = {v___y_1272_, v_tag_1274_};
return _res;
}
else
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = l_Lean_Expr_appFn_x21(v_snd_1146_);
v___x_1276_ = l_Lean_Expr_appArg_x21(v___x_1275_);
lean_dec_ref(v___x_1275_);
v___x_1277_ = l_Lean_Expr_appArg_x21(v_snd_1146_);
v_fst_1238_ = v___x_1145_;
v_fst_1239_ = v___x_1276_;
v_snd_1240_ = v___x_1277_;
goto v___jp_1237_;
}
}
else
{
lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; 
v___x_1278_ = l_Lean_Expr_appFn_x21(v_snd_1146_);
v___x_1279_ = l_Lean_Expr_appFn_x21(v___x_1278_);
lean_dec_ref(v___x_1278_);
v___x_1280_ = l_Lean_Expr_appArg_x21(v___x_1279_);
lean_dec_ref(v___x_1279_);
v___x_1281_ = l_Lean_Expr_appArg_x21(v_snd_1146_);
v_fst_1238_ = v___x_1140_;
v_fst_1239_ = v___x_1280_;
v_snd_1240_ = v___x_1281_;
goto v___jp_1237_;
}
v___jp_1153_:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; uint8_t v_tag_1158_; 
v___x_1156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1156_, 0, v_proof_1155_);
v___x_1157_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1157_, 0, v___y_1154_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
lean_ctor_set_uint8(v___x_1157_, sizeof(void*)*2, v___x_1140_);
v_tag_1158_ = 0;
struct lean_results_1 _res = {v___x_1157_, v_tag_1158_};
return _res;
}
v___jp_1160_:
{
lean_object* v___y_1167_; uint8_t v___y_1168_; lean_object* v___y_1169_; uint8_t v___y_1170_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___y_1162_, v___y_1164_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___x_1159_, v___y_1164_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
if (v___y_1161_ == 0)
{
v___y_1154_ = v___y_1167_;
v_proof_1155_ = v___y_1169_;
goto v___jp_1153_;
}
else
{
lean_object* v___y_1171_; uint8_t v___y_1172_; 
lean_inc(v___y_1169_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1169_, v___x_1140_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
v___y_1171_ = _res.v0;
v___y_1172_ = _res.v1;
}
if (v___y_1172_ == 0)
{
lean_dec(v___y_1169_);
v___y_1154_ = v___y_1167_;
v_proof_1155_ = v___y_1171_;
goto v___jp_1153_;
}
else
{
uint8_t v___x_1173_; 
lean_dec(v___y_1167_);
v___x_1173_ = l_Lean_Exception_isInterrupt(v___y_1171_);
if (v___x_1173_ == 0)
{
uint8_t v___x_1174_; 
lean_inc(v___y_1171_);
v___x_1174_ = l_Lean_Exception_isRuntime(v___y_1171_);
if (v___x_1174_ == 0)
{
lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; uint8_t v_tag_1187_; 
v___x_1175_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__1, &l_Lean_Meta_rwMatcher___lam__2___closed__1_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__1);
v___x_1176_ = l_Lean_MessageData_ofExpr(v___y_1169_);
v___x_1177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1177_, 0, v___x_1175_);
lean_ctor_set(v___x_1177_, 1, v___x_1176_);
v___x_1178_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__3, &l_Lean_Meta_rwMatcher___lam__2___closed__3_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__3);
v___x_1179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1177_);
lean_ctor_set(v___x_1179_, 1, v___x_1178_);
v___x_1180_ = l_Lean_Exception_toMessageData(v___y_1171_);
lean_dec(v___y_1171_);
v___x_1181_ = l_Lean_indentD(v___x_1180_);
v___x_1182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1179_);
lean_ctor_set(v___x_1182_, 1, v___x_1181_);
v___x_1183_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__5, &l_Lean_Meta_rwMatcher___lam__2___closed__5_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__5);
v___x_1184_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1182_);
lean_ctor_set(v___x_1184_, 1, v___x_1183_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1184_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1187_};
return _res;
}
else
{
uint8_t v_tag_1188_; 
lean_dec(v___y_1169_);
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1171_, v_tag_1188_};
return _res;
}
}
else
{
uint8_t v_tag_1189_; 
lean_dec(v___y_1169_);
v_tag_1189_ = 1;
struct lean_results_1 _res = {v___y_1171_, v_tag_1189_};
return _res;
}
}
}
}
v___jp_1190_:
{
lean_object* v___x_1198_; lean_object* v___x_1199_; uint8_t v___x_1200_; 
v___x_1198_ = lean_array_get_size(v_a_1197_);
v___x_1199_ = lean_unsigned_to_nat(0u);
v___x_1200_ = lean_nat_dec_eq(v___x_1198_, v___x_1199_);
if (v___x_1200_ == 0)
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; uint8_t v_tag_1213_; 
lean_dec_ref(v___y_1194_);
lean_dec_ref(v___x_1159_);
v___x_1201_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__7, &l_Lean_Meta_rwMatcher___lam__2___closed__7_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__7);
v___x_1202_ = l_Lean_MessageData_ofConstName(v___x_1143_, v___x_1200_);
v___x_1203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1203_, 0, v___x_1201_);
lean_ctor_set(v___x_1203_, 1, v___x_1202_);
v___x_1204_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__9, &l_Lean_Meta_rwMatcher___lam__2___closed__9_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__9);
v___x_1205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1203_);
lean_ctor_set(v___x_1205_, 1, v___x_1204_);
v___x_1206_ = lean_array_to_list(v_a_1197_);
v___x_1207_ = lean_box(0);
v___x_1208_ = l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(v___x_1206_, v___x_1207_);
v___x_1209_ = l_Lean_MessageData_ofList(v___x_1208_);
v___x_1210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1205_);
lean_ctor_set(v___x_1210_, 1, v___x_1209_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1210_, v___y_1193_, v___y_1191_, v___y_1196_, v___y_1195_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
v_tag_1213_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1213_};
return _res;
}
else
{
lean_dec_ref(v_a_1197_);
lean_dec(v___x_1143_);
v___y_1161_ = v___y_1192_;
v___y_1162_ = v___y_1194_;
v___y_1163_ = v___y_1193_;
v___y_1164_ = v___y_1191_;
v___y_1165_ = v___y_1196_;
v___y_1166_ = v___y_1195_;
goto v___jp_1160_;
}
}
v___jp_1217_:
{
lean_object* v___x_1224_; size_t v_sz_1225_; lean_object* v___y_1226_; uint8_t v___y_1227_; 
v___x_1224_ = lean_box(0);
v_sz_1225_ = lean_array_size(v___x_1216_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(v___x_1216_, v_sz_1225_, v___x_1215_, v___x_1224_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v___x_1231_; 
lean_dec(v___y_1226_);
v___x_1228_ = lean_unsigned_to_nat(0u);
v___x_1229_ = lean_array_get_size(v___x_1216_);
v___x_1230_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__10));
v___x_1231_ = lean_nat_dec_lt(v___x_1228_, v___x_1229_);
if (v___x_1231_ == 0)
{
lean_dec_ref(v___x_1216_);
v___y_1191_ = v___y_1221_;
v___y_1192_ = v___y_1218_;
v___y_1193_ = v___y_1220_;
v___y_1194_ = v___y_1219_;
v___y_1195_ = v___y_1223_;
v___y_1196_ = v___y_1222_;
v_a_1197_ = v___x_1230_;
goto v___jp_1190_;
}
else
{
size_t v___x_1232_; lean_object* v___y_1233_; uint8_t v___y_1234_; 
v___x_1232_ = lean_usize_of_nat(v___x_1229_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(v___x_1216_, v___x_1215_, v___x_1232_, v___x_1230_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
v___y_1233_ = _res.v0;
v___y_1234_ = _res.v1;
}
lean_dec_ref(v___x_1216_);
if (v___y_1234_ == 0)
{
v___y_1191_ = v___y_1221_;
v___y_1192_ = v___y_1218_;
v___y_1193_ = v___y_1220_;
v___y_1194_ = v___y_1219_;
v___y_1195_ = v___y_1223_;
v___y_1196_ = v___y_1222_;
v_a_1197_ = v___y_1233_;
goto v___jp_1190_;
}
else
{
uint8_t v_tag_1235_; 
lean_dec_ref(v___y_1219_);
lean_dec_ref(v___x_1159_);
lean_dec(v___x_1143_);
v_tag_1235_ = 1;
struct lean_results_1 _res = {v___y_1233_, v_tag_1235_};
return _res;
}
}
}
else
{
uint8_t v_tag_1236_; 
lean_dec_ref(v___y_1219_);
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1159_);
lean_dec(v___x_1143_);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1236_};
return _res;
}
}
v___jp_1237_:
{
lean_object* v___y_1241_; uint8_t v___y_1242_; 
lean_inc_ref(v_fst_1239_);
lean_inc_ref(v_e_1144_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_1144_, v_fst_1239_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v___y_1241_ = _res.v0;
v___y_1242_ = _res.v1;
}
if (v___y_1242_ == 0)
{
uint8_t v___x_1243_; 
v___x_1243_ = lean_unbox(v___y_1241_);
lean_dec(v___y_1241_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; uint8_t v_tag_1259_; 
lean_dec_ref(v_snd_1240_);
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1159_);
v___x_1244_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__12, &l_Lean_Meta_rwMatcher___lam__2___closed__12_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__12);
v___x_1245_ = l_Lean_MessageData_ofExpr(v_fst_1239_);
v___x_1246_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1246_, 0, v___x_1244_);
lean_ctor_set(v___x_1246_, 1, v___x_1245_);
v___x_1247_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__14, &l_Lean_Meta_rwMatcher___lam__2___closed__14_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__14);
v___x_1248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1248_, 0, v___x_1246_);
lean_ctor_set(v___x_1248_, 1, v___x_1247_);
v___x_1249_ = l_Lean_MessageData_ofConstName(v___x_1143_, v___x_1145_);
v___x_1250_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1250_, 0, v___x_1248_);
lean_ctor_set(v___x_1250_, 1, v___x_1249_);
v___x_1251_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__16, &l_Lean_Meta_rwMatcher___lam__2___closed__16_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__16);
v___x_1252_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1250_);
lean_ctor_set(v___x_1252_, 1, v___x_1251_);
v___x_1253_ = l_Lean_MessageData_ofExpr(v_e_1144_);
v___x_1254_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1254_, 0, v___x_1252_);
lean_ctor_set(v___x_1254_, 1, v___x_1253_);
v___x_1255_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_1256_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1256_, 0, v___x_1254_);
lean_ctor_set(v___x_1256_, 1, v___x_1255_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1256_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
v_tag_1259_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1259_};
return _res;
}
else
{
lean_dec_ref(v_fst_1239_);
lean_dec_ref(v_e_1144_);
v___y_1218_ = v_fst_1238_;
v___y_1219_ = v_snd_1240_;
v___y_1220_ = v___y_1148_;
v___y_1221_ = v___y_1149_;
v___y_1222_ = v___y_1150_;
v___y_1223_ = v___y_1151_;
goto v___jp_1217_;
}
}
else
{
uint8_t v_tag_1260_; 
lean_dec_ref(v_snd_1240_);
lean_dec_ref(v_fst_1239_);
lean_dec_ref(v___x_1216_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_e_1144_);
lean_dec(v___x_1143_);
v_tag_1260_ = 1;
struct lean_results_1 _res = {v___y_1241_, v_tag_1260_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___lam__4___boxed(lean_object* v___x_1282_, lean_object* v___x_1283_, lean_object* v_fst_1284_, lean_object* v___x_1285_, lean_object* v_e_1286_, lean_object* v___x_1287_, lean_object* v_snd_1288_, lean_object* v_____r_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
uint8_t v___x_86608__boxed_1295_; uint8_t v___x_86612__boxed_1296_; lean_object* v_res_1297_; 
v___x_86608__boxed_1295_ = lean_unbox(v___x_1282_);
v___x_86612__boxed_1296_ = lean_unbox(v___x_1287_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__4(v___x_86608__boxed_1295_, v___x_1283_, v_fst_1284_, v___x_1285_, v_e_1286_, v___x_86612__boxed_1296_, v_snd_1288_, v_____r_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v___y_1293_);
lean_dec_ref(v___y_1292_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec_ref(v_snd_1288_);
return v_res_1297_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(lean_object* v_cls_1301_, lean_object* v_msg_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_){
_start:
{
lean_object* v_ref_1308_; lean_object* v___y_1309_; uint8_t v___y_1310_; lean_object* v___x_1311_; lean_object* v_traceState_1312_; lean_object* v_env_1313_; lean_object* v_nextMacroScope_1314_; lean_object* v_ngen_1315_; lean_object* v_auxDeclNGen_1316_; lean_object* v_cache_1317_; lean_object* v_recordedDeps_1318_; lean_object* v_messages_1319_; lean_object* v_infoState_1320_; lean_object* v_snapshotTasks_1321_; lean_object* v___x_1323_; uint8_t v_isShared_1324_; uint8_t v_isSharedCheck_1349_; 
v_ref_1308_ = lean_ctor_get(v___y_1305_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(v_msg_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
v___y_1309_ = _res.v0;
v___y_1310_ = _res.v1;
}
v___x_1311_ = lean_st_ref_take(v___y_1306_);
v_traceState_1312_ = lean_ctor_get(v___x_1311_, 4);
v_env_1313_ = lean_ctor_get(v___x_1311_, 0);
v_nextMacroScope_1314_ = lean_ctor_get(v___x_1311_, 1);
v_ngen_1315_ = lean_ctor_get(v___x_1311_, 2);
v_auxDeclNGen_1316_ = lean_ctor_get(v___x_1311_, 3);
v_cache_1317_ = lean_ctor_get(v___x_1311_, 5);
v_recordedDeps_1318_ = lean_ctor_get(v___x_1311_, 6);
v_messages_1319_ = lean_ctor_get(v___x_1311_, 7);
v_infoState_1320_ = lean_ctor_get(v___x_1311_, 8);
v_snapshotTasks_1321_ = lean_ctor_get(v___x_1311_, 9);
v_isSharedCheck_1349_ = !lean_is_exclusive(v___x_1311_);
if (v_isSharedCheck_1349_ == 0)
{
v___x_1323_ = v___x_1311_;
v_isShared_1324_ = v_isSharedCheck_1349_;
goto v_resetjp_1322_;
}
else
{
lean_inc(v_snapshotTasks_1321_);
lean_inc(v_infoState_1320_);
lean_inc(v_messages_1319_);
lean_inc(v_recordedDeps_1318_);
lean_inc(v_cache_1317_);
lean_inc(v_traceState_1312_);
lean_inc(v_auxDeclNGen_1316_);
lean_inc(v_ngen_1315_);
lean_inc(v_nextMacroScope_1314_);
lean_inc(v_env_1313_);
lean_dec(v___x_1311_);
v___x_1323_ = lean_box(0);
v_isShared_1324_ = v_isSharedCheck_1349_;
goto v_resetjp_1322_;
}
v_resetjp_1322_:
{
uint64_t v_tid_1325_; lean_object* v_traces_1326_; lean_object* v___x_1328_; uint8_t v_isShared_1329_; uint8_t v_isSharedCheck_1348_; 
v_tid_1325_ = lean_ctor_get_uint64(v_traceState_1312_, sizeof(void*)*1);
v_traces_1326_ = lean_ctor_get(v_traceState_1312_, 0);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_traceState_1312_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1328_ = v_traceState_1312_;
v_isShared_1329_ = v_isSharedCheck_1348_;
goto v_resetjp_1327_;
}
else
{
lean_inc(v_traces_1326_);
lean_dec(v_traceState_1312_);
v___x_1328_ = lean_box(0);
v_isShared_1329_ = v_isSharedCheck_1348_;
goto v_resetjp_1327_;
}
v_resetjp_1327_:
{
lean_object* v___x_1330_; lean_object* v___x_1331_; double v___x_1332_; uint8_t v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1341_; 
v___x_1330_ = lean_box(0);
v___x_1331_ = lean_box(0);
v___x_1332_ = lean_float_of_bits(0ULL);
v___x_1333_ = 0;
v___x_1334_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__0));
v___x_1335_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1335_, 0, v_cls_1301_);
lean_ctor_set(v___x_1335_, 1, v___x_1331_);
lean_ctor_set(v___x_1335_, 2, v___x_1334_);
lean_ctor_set_float(v___x_1335_, sizeof(void*)*3, v___x_1332_);
lean_ctor_set_float(v___x_1335_, sizeof(void*)*3 + 8, v___x_1332_);
lean_ctor_set_uint8(v___x_1335_, sizeof(void*)*3 + 16, v___x_1333_);
v___x_1336_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__1));
v___x_1337_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1337_, 0, v___x_1335_);
lean_ctor_set(v___x_1337_, 1, v___y_1309_);
lean_ctor_set(v___x_1337_, 2, v___x_1336_);
lean_inc(v_ref_1308_);
v___x_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1338_, 0, v_ref_1308_);
lean_ctor_set(v___x_1338_, 1, v___x_1337_);
v___x_1339_ = l_Lean_PersistentArray_push___redArg(v_traces_1326_, v___x_1338_);
if (v_isShared_1329_ == 0)
{
lean_ctor_set(v___x_1328_, 0, v___x_1339_);
v___x_1341_ = v___x_1328_;
goto v_reusejp_1340_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___x_1339_);
lean_ctor_set_uint64(v_reuseFailAlloc_1347_, sizeof(void*)*1, v_tid_1325_);
v___x_1341_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1340_;
}
v_reusejp_1340_:
{
lean_object* v___x_1343_; 
if (v_isShared_1324_ == 0)
{
lean_ctor_set(v___x_1323_, 4, v___x_1341_);
v___x_1343_ = v___x_1323_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_env_1313_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_nextMacroScope_1314_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_ngen_1315_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v_auxDeclNGen_1316_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v___x_1341_);
lean_ctor_set(v_reuseFailAlloc_1346_, 5, v_cache_1317_);
lean_ctor_set(v_reuseFailAlloc_1346_, 6, v_recordedDeps_1318_);
lean_ctor_set(v_reuseFailAlloc_1346_, 7, v_messages_1319_);
lean_ctor_set(v_reuseFailAlloc_1346_, 8, v_infoState_1320_);
lean_ctor_set(v_reuseFailAlloc_1346_, 9, v_snapshotTasks_1321_);
v___x_1343_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; uint8_t v_tag_1345_; 
v___x_1344_ = lean_st_ref_put(v___y_1306_, v___x_1343_);
v_tag_1345_ = 0;
struct lean_results_1 _res = {v___x_1330_, v_tag_1345_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___boxed(lean_object* v_cls_1350_, lean_object* v_msg_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v_cls_1350_, v_msg_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
return v_res_1357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17(lean_object* v_opts_1358_, lean_object* v_opt_1359_){
_start:
{
lean_object* v_name_1360_; lean_object* v_defValue_1361_; lean_object* v_map_1362_; lean_object* v___x_1363_; 
v_name_1360_ = lean_ctor_get(v_opt_1359_, 0);
v_defValue_1361_ = lean_ctor_get(v_opt_1359_, 1);
v_map_1362_ = lean_ctor_get(v_opts_1358_, 0);
v___x_1363_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1362_, v_name_1360_);
if (!lean_is_scalar(v___x_1363_))
{
lean_object* v_val_1364_; 
v_val_1364_ = lean_ctor_get(v___x_1363_, 0);
lean_inc(v_val_1364_);
lean_dec_ref_known(v___x_1363_, 1);
if (lean_obj_tag(v_val_1364_) == 3)
{
lean_object* v_v_1365_; 
v_v_1365_ = lean_ctor_get(v_val_1364_, 0);
lean_inc(v_v_1365_);
lean_dec_ref_known(v_val_1364_, 1);
return v_v_1365_;
}
else
{
lean_dec(v_val_1364_);
lean_inc(v_defValue_1361_);
return v_defValue_1361_;
}
}
else
{
lean_inc(v_defValue_1361_);
return v_defValue_1361_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17___boxed(lean_object* v_opts_1366_, lean_object* v_opt_1367_){
_start:
{
lean_object* v_res_1368_; 
v_res_1368_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17(v_opts_1366_, v_opt_1367_);
lean_dec_ref(v_opt_1367_);
lean_dec_ref(v_opts_1366_);
return v_res_1368_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(lean_object* v_x_1369_){
_start:
{
if (lean_ptr_tag(v_x_1369_) == 0)
{
lean_object* v_a_1371_; uint8_t v_tag_1372_; 
v_a_1371_ = lean_ctor_get(v_x_1369_, 0);
v_tag_1372_ = 1;
lean_inc(v_a_1371_);
struct lean_results_1 _res = {v_a_1371_, v_tag_1372_};
return _res;
}
else
{
lean_object* v_a_1373_; uint8_t v_tag_1374_; 
v_a_1373_ = lean_ctor_get(v_x_1369_, 0);
v_tag_1374_ = 0;
lean_inc(v_a_1373_);
struct lean_results_1 _res = {v_a_1373_, v_tag_1374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg___boxed(lean_object* v_x_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(v_x_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
lean_dec_ref(v_x_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16(lean_object* v_e_1378_){
_start:
{
if (lean_ptr_tag(v_e_1378_) == 0)
{
uint8_t v___x_1379_; 
v___x_1379_ = 2;
return v___x_1379_;
}
else
{
uint8_t v___x_1380_; 
v___x_1380_ = 0;
return v___x_1380_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16___boxed(lean_object* v_e_1381_){
_start:
{
uint8_t v_res_1382_; lean_object* v_r_1383_; 
v_res_1382_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16(v_e_1381_);
lean_dec_ref(v_e_1381_);
v_r_1383_ = lean_box(v_res_1382_);
return v_r_1383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16(size_t v_sz_1384_, size_t v_i_1385_, lean_object* v_bs_1386_){
_start:
{
uint8_t v___x_1387_; 
v___x_1387_ = lean_usize_dec_lt(v_i_1385_, v_sz_1384_);
if (v___x_1387_ == 0)
{
return v_bs_1386_;
}
else
{
lean_object* v_v_1388_; lean_object* v_msg_1389_; lean_object* v___x_1390_; lean_object* v_bs_x27_1391_; size_t v___x_1392_; size_t v___x_1393_; lean_object* v___x_1394_; 
v_v_1388_ = lean_array_uget_borrowed(v_bs_1386_, v_i_1385_);
v_msg_1389_ = lean_ctor_get(v_v_1388_, 1);
lean_inc_ref(v_msg_1389_);
v___x_1390_ = lean_unsigned_to_nat(0u);
v_bs_x27_1391_ = lean_array_uset(v_bs_1386_, v_i_1385_, v___x_1390_);
v___x_1392_ = ((size_t)1ULL);
v___x_1393_ = lean_usize_add(v_i_1385_, v___x_1392_);
v___x_1394_ = lean_array_uset(v_bs_x27_1391_, v_i_1385_, v_msg_1389_);
v_i_1385_ = v___x_1393_;
v_bs_1386_ = v___x_1394_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16___boxed(lean_object* v_sz_1396_, lean_object* v_i_1397_, lean_object* v_bs_1398_){
_start:
{
size_t v_sz_boxed_1399_; size_t v_i_boxed_1400_; lean_object* v_res_1401_; 
v_sz_boxed_1399_ = lean_unbox_usize(v_sz_1396_);
lean_dec(v_sz_1396_);
v_i_boxed_1400_ = lean_unbox_usize(v_i_1397_);
lean_dec(v_i_1397_);
v_res_1401_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16(v_sz_boxed_1399_, v_i_boxed_1400_, v_bs_1398_);
return v_res_1401_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14(lean_object* v_oldTraces_1402_, lean_object* v_data_1403_, lean_object* v_ref_1404_, lean_object* v_msg_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_toCold_1411_; lean_object* v_currRecDepth_1412_; lean_object* v_ref_1413_; uint16_t v_optionFlags_1414_; uint8_t v_suppressElabErrors_1415_; uint8_t v_checkDeprecated_1416_; uint8_t v_isRecordingDeps_1417_; lean_object* v_ref_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v_traceState_1421_; lean_object* v_traces_1422_; lean_object* v___x_1423_; size_t v_sz_1424_; size_t v___x_1425_; lean_object* v___x_1426_; lean_object* v_msg_1427_; lean_object* v___y_1428_; uint8_t v___y_1429_; lean_object* v___x_1430_; lean_object* v_traceState_1431_; lean_object* v_env_1432_; lean_object* v_nextMacroScope_1433_; lean_object* v_ngen_1434_; lean_object* v_auxDeclNGen_1435_; lean_object* v_cache_1436_; lean_object* v_recordedDeps_1437_; lean_object* v_messages_1438_; lean_object* v_infoState_1439_; lean_object* v_snapshotTasks_1440_; lean_object* v___x_1442_; uint8_t v_isShared_1443_; uint8_t v_isSharedCheck_1461_; 
v_toCold_1411_ = lean_ctor_get(v___y_1408_, 0);
v_currRecDepth_1412_ = lean_ctor_get(v___y_1408_, 1);
v_ref_1413_ = lean_ctor_get(v___y_1408_, 2);
v_optionFlags_1414_ = lean_ctor_get_uint16(v___y_1408_, sizeof(void*)*3);
v_suppressElabErrors_1415_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 2);
v_checkDeprecated_1416_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1417_ = lean_ctor_get_uint8(v___y_1408_, sizeof(void*)*3 + 4);
v_ref_1418_ = l_Lean_replaceRef(v_ref_1404_, v_ref_1413_);
lean_inc(v_currRecDepth_1412_);
lean_inc_ref(v_toCold_1411_);
v___x_1419_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1419_, 0, v_toCold_1411_);
lean_ctor_set(v___x_1419_, 1, v_currRecDepth_1412_);
lean_ctor_set(v___x_1419_, 2, v_ref_1418_);
lean_ctor_set_uint16(v___x_1419_, sizeof(void*)*3, v_optionFlags_1414_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 2, v_suppressElabErrors_1415_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 3, v_checkDeprecated_1416_);
lean_ctor_set_uint8(v___x_1419_, sizeof(void*)*3 + 4, v_isRecordingDeps_1417_);
v___x_1420_ = lean_st_ref_get(v___y_1409_);
v_traceState_1421_ = lean_ctor_get(v___x_1420_, 4);
lean_inc_ref(v_traceState_1421_);
lean_dec(v___x_1420_);
v_traces_1422_ = lean_ctor_get(v_traceState_1421_, 0);
lean_inc_ref(v_traces_1422_);
lean_dec_ref(v_traceState_1421_);
v___x_1423_ = l_Lean_PersistentArray_toArray___redArg(v_traces_1422_);
lean_dec_ref(v_traces_1422_);
v_sz_1424_ = lean_array_size(v___x_1423_);
v___x_1425_ = ((size_t)0ULL);
v___x_1426_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14_spec__16(v_sz_1424_, v___x_1425_, v___x_1423_);
v_msg_1427_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_1427_, 0, v_data_1403_);
lean_ctor_set(v_msg_1427_, 1, v_msg_1405_);
lean_ctor_set(v_msg_1427_, 2, v___x_1426_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3_spec__4(v_msg_1427_, v___y_1406_, v___y_1407_, v___x_1419_, v___y_1409_);
v___y_1428_ = _res.v0;
v___y_1429_ = _res.v1;
}
lean_dec_ref_known(v___x_1419_, 3);
v___x_1430_ = lean_st_ref_take(v___y_1409_);
v_traceState_1431_ = lean_ctor_get(v___x_1430_, 4);
v_env_1432_ = lean_ctor_get(v___x_1430_, 0);
v_nextMacroScope_1433_ = lean_ctor_get(v___x_1430_, 1);
v_ngen_1434_ = lean_ctor_get(v___x_1430_, 2);
v_auxDeclNGen_1435_ = lean_ctor_get(v___x_1430_, 3);
v_cache_1436_ = lean_ctor_get(v___x_1430_, 5);
v_recordedDeps_1437_ = lean_ctor_get(v___x_1430_, 6);
v_messages_1438_ = lean_ctor_get(v___x_1430_, 7);
v_infoState_1439_ = lean_ctor_get(v___x_1430_, 8);
v_snapshotTasks_1440_ = lean_ctor_get(v___x_1430_, 9);
v_isSharedCheck_1461_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1461_ == 0)
{
v___x_1442_ = v___x_1430_;
v_isShared_1443_ = v_isSharedCheck_1461_;
goto v_resetjp_1441_;
}
else
{
lean_inc(v_snapshotTasks_1440_);
lean_inc(v_infoState_1439_);
lean_inc(v_messages_1438_);
lean_inc(v_recordedDeps_1437_);
lean_inc(v_cache_1436_);
lean_inc(v_traceState_1431_);
lean_inc(v_auxDeclNGen_1435_);
lean_inc(v_ngen_1434_);
lean_inc(v_nextMacroScope_1433_);
lean_inc(v_env_1432_);
lean_dec(v___x_1430_);
v___x_1442_ = lean_box(0);
v_isShared_1443_ = v_isSharedCheck_1461_;
goto v_resetjp_1441_;
}
v_resetjp_1441_:
{
uint64_t v_tid_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1459_; 
v_tid_1444_ = lean_ctor_get_uint64(v_traceState_1431_, sizeof(void*)*1);
v_isSharedCheck_1459_ = !lean_is_exclusive(v_traceState_1431_);
if (v_isSharedCheck_1459_ == 0)
{
lean_object* v_unused_1460_; 
v_unused_1460_ = lean_ctor_get(v_traceState_1431_, 0);
lean_dec(v_unused_1460_);
v___x_1446_ = v_traceState_1431_;
v_isShared_1447_ = v_isSharedCheck_1459_;
goto v_resetjp_1445_;
}
else
{
lean_dec(v_traceState_1431_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1459_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1452_; 
v___x_1448_ = lean_box(0);
v___x_1449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1449_, 0, v_ref_1404_);
lean_ctor_set(v___x_1449_, 1, v___y_1428_);
v___x_1450_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_1402_, v___x_1449_);
if (v_isShared_1447_ == 0)
{
lean_ctor_set(v___x_1446_, 0, v___x_1450_);
v___x_1452_ = v___x_1446_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1458_; 
v_reuseFailAlloc_1458_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1458_, 0, v___x_1450_);
lean_ctor_set_uint64(v_reuseFailAlloc_1458_, sizeof(void*)*1, v_tid_1444_);
v___x_1452_ = v_reuseFailAlloc_1458_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
lean_object* v___x_1454_; 
if (v_isShared_1443_ == 0)
{
lean_ctor_set(v___x_1442_, 4, v___x_1452_);
v___x_1454_ = v___x_1442_;
goto v_reusejp_1453_;
}
else
{
lean_object* v_reuseFailAlloc_1457_; 
v_reuseFailAlloc_1457_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1457_, 0, v_env_1432_);
lean_ctor_set(v_reuseFailAlloc_1457_, 1, v_nextMacroScope_1433_);
lean_ctor_set(v_reuseFailAlloc_1457_, 2, v_ngen_1434_);
lean_ctor_set(v_reuseFailAlloc_1457_, 3, v_auxDeclNGen_1435_);
lean_ctor_set(v_reuseFailAlloc_1457_, 4, v___x_1452_);
lean_ctor_set(v_reuseFailAlloc_1457_, 5, v_cache_1436_);
lean_ctor_set(v_reuseFailAlloc_1457_, 6, v_recordedDeps_1437_);
lean_ctor_set(v_reuseFailAlloc_1457_, 7, v_messages_1438_);
lean_ctor_set(v_reuseFailAlloc_1457_, 8, v_infoState_1439_);
lean_ctor_set(v_reuseFailAlloc_1457_, 9, v_snapshotTasks_1440_);
v___x_1454_ = v_reuseFailAlloc_1457_;
goto v_reusejp_1453_;
}
v_reusejp_1453_:
{
lean_object* v___x_1455_; uint8_t v_tag_1456_; 
v___x_1455_ = lean_st_ref_put(v___y_1409_, v___x_1454_);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v___x_1448_, v_tag_1456_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14___boxed(lean_object* v_oldTraces_1462_, lean_object* v_data_1463_, lean_object* v_ref_1464_, lean_object* v_msg_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14(v_oldTraces_1462_, v_data_1463_, v_ref_1464_, v_msg_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
return v_res_1471_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1(void){
_start:
{
lean_object* v___x_1473_; lean_object* v___x_1474_; 
v___x_1473_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__0));
v___x_1474_ = l_Lean_stringToMessageData(v___x_1473_);
return v___x_1474_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12(lean_object* v_cls_1475_, uint8_t v_collapsed_1476_, lean_object* v_tag_1477_, lean_object* v_opts_1478_, uint8_t v_clsEnabled_1479_, lean_object* v_oldTraces_1480_, lean_object* v_msg_1481_, lean_object* v_resStartStop_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
lean_object* v_fst_1488_; lean_object* v_snd_1489_; lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v_data_1493_; lean_object* v_fst_1499_; lean_object* v_snd_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; lean_object* v___y_1504_; lean_object* v_a_1505_; uint8_t v___y_1520_; double v___y_1553_; 
v_fst_1488_ = lean_ctor_get(v_resStartStop_1482_, 0);
lean_inc(v_fst_1488_);
v_snd_1489_ = lean_ctor_get(v_resStartStop_1482_, 1);
lean_inc(v_snd_1489_);
lean_dec_ref(v_resStartStop_1482_);
v_fst_1499_ = lean_ctor_get(v_snd_1489_, 0);
lean_inc(v_fst_1499_);
v_snd_1500_ = lean_ctor_get(v_snd_1489_, 1);
lean_inc(v_snd_1500_);
lean_dec(v_snd_1489_);
v___x_1501_ = l_Lean_trace_profiler;
v___x_1502_ = l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(v_opts_1478_, v___x_1501_);
if (v___x_1502_ == 0)
{
v___y_1520_ = v___x_1502_;
goto v___jp_1519_;
}
else
{
lean_object* v___x_1558_; uint8_t v___x_1559_; 
v___x_1558_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1559_ = l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(v_opts_1478_, v___x_1558_);
if (v___x_1559_ == 0)
{
lean_object* v___x_1560_; lean_object* v___x_1561_; double v___x_1562_; double v___x_1563_; double v___x_1564_; 
v___x_1560_ = l_Lean_trace_profiler_threshold;
v___x_1561_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17(v_opts_1478_, v___x_1560_);
v___x_1562_ = lean_float_of_nat(v___x_1561_);
lean_dec(v___x_1561_);
v___x_1563_ = lean_float_of_bits(4652007308841189376ULL);
v___x_1564_ = lean_float_div(v___x_1562_, v___x_1563_);
v___y_1553_ = v___x_1564_;
goto v___jp_1552_;
}
else
{
lean_object* v___x_1565_; lean_object* v___x_1566_; double v___x_1567_; 
v___x_1565_ = l_Lean_trace_profiler_threshold;
v___x_1566_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__17(v_opts_1478_, v___x_1565_);
v___x_1567_ = lean_float_of_nat(v___x_1566_);
lean_dec(v___x_1566_);
v___y_1553_ = v___x_1567_;
goto v___jp_1552_;
}
}
v___jp_1490_:
{
lean_object* v___y_1494_; uint8_t v___y_1495_; 
lean_inc(v___y_1491_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__14(v_oldTraces_1480_, v_data_1493_, v___y_1491_, v___y_1492_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v___y_1494_ = _res.v0;
v___y_1495_ = _res.v1;
}
if (v___y_1495_ == 0)
{
lean_object* v___y_1496_; uint8_t v___y_1497_; 
lean_dec(v___y_1494_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(v_fst_1488_);
v___y_1496_ = _res.v0;
v___y_1497_ = _res.v1;
}
lean_dec(v_fst_1488_);
struct lean_results_1 _res = {v___y_1496_, v___y_1497_};
return _res;
}
else
{
uint8_t v_tag_1498_; 
lean_dec(v_fst_1488_);
v_tag_1498_ = 1;
struct lean_results_1 _res = {v___y_1494_, v_tag_1498_};
return _res;
}
}
v___jp_1503_:
{
uint8_t v_result_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; double v___x_1509_; lean_object* v_data_1510_; 
v_result_1506_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__16(v_fst_1488_);
v___x_1507_ = lean_box(v_result_1506_);
v___x_1508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1507_);
v___x_1509_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_1477_);
lean_inc_ref(v___x_1508_);
lean_inc(v_cls_1475_);
v_data_1510_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1510_, 0, v_cls_1475_);
lean_ctor_set(v_data_1510_, 1, v___x_1508_);
lean_ctor_set(v_data_1510_, 2, v_tag_1477_);
lean_ctor_set_float(v_data_1510_, sizeof(void*)*3, v___x_1509_);
lean_ctor_set_float(v_data_1510_, sizeof(void*)*3 + 8, v___x_1509_);
lean_ctor_set_uint8(v_data_1510_, sizeof(void*)*3 + 16, v_collapsed_1476_);
if (v___x_1502_ == 0)
{
lean_dec_ref_known(v___x_1508_, 1);
lean_dec(v_snd_1500_);
lean_dec(v_fst_1499_);
lean_dec_ref(v_tag_1477_);
lean_dec(v_cls_1475_);
v___y_1491_ = v___y_1504_;
v___y_1492_ = v_a_1505_;
v_data_1493_ = v_data_1510_;
goto v___jp_1490_;
}
else
{
lean_object* v_data_1511_; double v___x_1512_; double v___x_1513_; 
lean_dec_ref_known(v_data_1510_, 3);
v_data_1511_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_1511_, 0, v_cls_1475_);
lean_ctor_set(v_data_1511_, 1, v___x_1508_);
lean_ctor_set(v_data_1511_, 2, v_tag_1477_);
v___x_1512_ = lean_unbox_float(v_fst_1499_);
lean_dec(v_fst_1499_);
lean_ctor_set_float(v_data_1511_, sizeof(void*)*3, v___x_1512_);
v___x_1513_ = lean_unbox_float(v_snd_1500_);
lean_dec(v_snd_1500_);
lean_ctor_set_float(v_data_1511_, sizeof(void*)*3 + 8, v___x_1513_);
lean_ctor_set_uint8(v_data_1511_, sizeof(void*)*3 + 16, v_collapsed_1476_);
v___y_1491_ = v___y_1504_;
v___y_1492_ = v_a_1505_;
v_data_1493_ = v_data_1511_;
goto v___jp_1490_;
}
}
v___jp_1514_:
{
lean_object* v_ref_1515_; lean_object* v___x_1516_; 
v_ref_1515_ = lean_ctor_get(v___y_1485_, 2);
lean_inc(v___y_1486_);
lean_inc_ref(v___y_1485_);
lean_inc(v___y_1484_);
lean_inc_ref(v___y_1483_);
lean_inc(v_fst_1488_);
v___x_1516_ = lean_apply_6(v_msg_1481_, v_fst_1488_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_, lean_box(0));
if (lean_ptr_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; 
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v___y_1504_ = v_ref_1515_;
v_a_1505_ = v_a_1517_;
goto v___jp_1503_;
}
else
{
lean_object* v___x_1518_; 
lean_dec_ref_known(v___x_1516_, 1);
v___x_1518_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___closed__1);
v___y_1504_ = v_ref_1515_;
v_a_1505_ = v___x_1518_;
goto v___jp_1503_;
}
}
v___jp_1519_:
{
if (v_clsEnabled_1479_ == 0)
{
if (v___y_1520_ == 0)
{
lean_object* v___x_1521_; lean_object* v_traceState_1522_; lean_object* v_env_1523_; lean_object* v_nextMacroScope_1524_; lean_object* v_ngen_1525_; lean_object* v_auxDeclNGen_1526_; lean_object* v_cache_1527_; lean_object* v_recordedDeps_1528_; lean_object* v_messages_1529_; lean_object* v_infoState_1530_; lean_object* v_snapshotTasks_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1551_; 
lean_dec(v_snd_1500_);
lean_dec(v_fst_1499_);
lean_dec_ref(v_msg_1481_);
lean_dec_ref(v_tag_1477_);
lean_dec(v_cls_1475_);
v___x_1521_ = lean_st_ref_take(v___y_1486_);
v_traceState_1522_ = lean_ctor_get(v___x_1521_, 4);
v_env_1523_ = lean_ctor_get(v___x_1521_, 0);
v_nextMacroScope_1524_ = lean_ctor_get(v___x_1521_, 1);
v_ngen_1525_ = lean_ctor_get(v___x_1521_, 2);
v_auxDeclNGen_1526_ = lean_ctor_get(v___x_1521_, 3);
v_cache_1527_ = lean_ctor_get(v___x_1521_, 5);
v_recordedDeps_1528_ = lean_ctor_get(v___x_1521_, 6);
v_messages_1529_ = lean_ctor_get(v___x_1521_, 7);
v_infoState_1530_ = lean_ctor_get(v___x_1521_, 8);
v_snapshotTasks_1531_ = lean_ctor_get(v___x_1521_, 9);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1521_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1533_ = v___x_1521_;
v_isShared_1534_ = v_isSharedCheck_1551_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_snapshotTasks_1531_);
lean_inc(v_infoState_1530_);
lean_inc(v_messages_1529_);
lean_inc(v_recordedDeps_1528_);
lean_inc(v_cache_1527_);
lean_inc(v_traceState_1522_);
lean_inc(v_auxDeclNGen_1526_);
lean_inc(v_ngen_1525_);
lean_inc(v_nextMacroScope_1524_);
lean_inc(v_env_1523_);
lean_dec(v___x_1521_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1551_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
uint64_t v_tid_1535_; lean_object* v_traces_1536_; lean_object* v___x_1538_; uint8_t v_isShared_1539_; uint8_t v_isSharedCheck_1550_; 
v_tid_1535_ = lean_ctor_get_uint64(v_traceState_1522_, sizeof(void*)*1);
v_traces_1536_ = lean_ctor_get(v_traceState_1522_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_traceState_1522_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1538_ = v_traceState_1522_;
v_isShared_1539_ = v_isSharedCheck_1550_;
goto v_resetjp_1537_;
}
else
{
lean_inc(v_traces_1536_);
lean_dec(v_traceState_1522_);
v___x_1538_ = lean_box(0);
v_isShared_1539_ = v_isSharedCheck_1550_;
goto v_resetjp_1537_;
}
v_resetjp_1537_:
{
lean_object* v___x_1540_; lean_object* v___x_1542_; 
v___x_1540_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_1480_, v_traces_1536_);
lean_dec_ref(v_traces_1536_);
if (v_isShared_1539_ == 0)
{
lean_ctor_set(v___x_1538_, 0, v___x_1540_);
v___x_1542_ = v___x_1538_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1540_);
lean_ctor_set_uint64(v_reuseFailAlloc_1549_, sizeof(void*)*1, v_tid_1535_);
v___x_1542_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
lean_object* v___x_1544_; 
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 4, v___x_1542_);
v___x_1544_ = v___x_1533_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1548_; 
v_reuseFailAlloc_1548_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1548_, 0, v_env_1523_);
lean_ctor_set(v_reuseFailAlloc_1548_, 1, v_nextMacroScope_1524_);
lean_ctor_set(v_reuseFailAlloc_1548_, 2, v_ngen_1525_);
lean_ctor_set(v_reuseFailAlloc_1548_, 3, v_auxDeclNGen_1526_);
lean_ctor_set(v_reuseFailAlloc_1548_, 4, v___x_1542_);
lean_ctor_set(v_reuseFailAlloc_1548_, 5, v_cache_1527_);
lean_ctor_set(v_reuseFailAlloc_1548_, 6, v_recordedDeps_1528_);
lean_ctor_set(v_reuseFailAlloc_1548_, 7, v_messages_1529_);
lean_ctor_set(v_reuseFailAlloc_1548_, 8, v_infoState_1530_);
lean_ctor_set(v_reuseFailAlloc_1548_, 9, v_snapshotTasks_1531_);
v___x_1544_ = v_reuseFailAlloc_1548_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
lean_object* v___x_1545_; lean_object* v___y_1546_; uint8_t v___y_1547_; 
v___x_1545_ = lean_st_ref_put(v___y_1486_, v___x_1544_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(v_fst_1488_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
lean_dec(v_fst_1488_);
struct lean_results_1 _res = {v___y_1546_, v___y_1547_};
return _res;
}
}
}
}
}
else
{
goto v___jp_1514_;
}
}
else
{
goto v___jp_1514_;
}
}
v___jp_1552_:
{
double v___x_1554_; double v___x_1555_; double v___x_1556_; uint8_t v___x_1557_; 
v___x_1554_ = lean_unbox_float(v_snd_1500_);
v___x_1555_ = lean_unbox_float(v_fst_1499_);
v___x_1556_ = lean_float_sub(v___x_1554_, v___x_1555_);
v___x_1557_ = lean_float_decLt(v___y_1553_, v___x_1556_);
v___y_1520_ = v___x_1557_;
goto v___jp_1519_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12___boxed(lean_object* v_cls_1568_, lean_object* v_collapsed_1569_, lean_object* v_tag_1570_, lean_object* v_opts_1571_, lean_object* v_clsEnabled_1572_, lean_object* v_oldTraces_1573_, lean_object* v_msg_1574_, lean_object* v_resStartStop_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_){
_start:
{
uint8_t v_collapsed_boxed_1581_; uint8_t v_clsEnabled_boxed_1582_; lean_object* v_res_1583_; 
v_collapsed_boxed_1581_ = lean_unbox(v_collapsed_1569_);
v_clsEnabled_boxed_1582_ = lean_unbox(v_clsEnabled_1572_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12(v_cls_1568_, v_collapsed_boxed_1581_, v_tag_1570_, v_opts_1571_, v_clsEnabled_boxed_1582_, v_oldTraces_1573_, v_msg_1574_, v_resStartStop_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec_ref(v_opts_1571_);
return v_res_1583_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg(lean_object* v_a_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_){
_start:
{
lean_object* v___y_1590_; uint8_t v___y_1591_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceRecMatcher_x3f(v_a_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
if (v___y_1591_ == 0)
{
if (lean_obj_tag(v___y_1590_) == 1)
{
lean_object* v_val_1592_; lean_object* v___x_1593_; 
lean_dec_ref(v_a_1584_);
v_val_1592_ = lean_ctor_get(v___y_1590_, 0);
lean_inc(v_val_1592_);
lean_dec_ref_known(v___y_1590_, 1);
v___x_1593_ = l_Lean_Expr_headBeta(v_val_1592_);
lean_dec(v_val_1592_);
v_a_1584_ = v___x_1593_;
goto _start;
}
else
{
lean_object* v___x_1596_; uint8_t v___x_1597_; 
lean_dec(v___y_1590_);
v___x_1596_ = l_Lean_Expr_headBeta(v_a_1584_);
v___x_1597_ = lean_expr_eqv(v_a_1584_, v___x_1596_);
if (v___x_1597_ == 0)
{
lean_dec_ref(v_a_1584_);
v_a_1584_ = v___x_1596_;
goto _start;
}
else
{
uint8_t v_tag_1600_; 
lean_dec_ref(v___x_1596_);
v_tag_1600_ = 0;
struct lean_results_1 _res = {v_a_1584_, v_tag_1600_};
return _res;
}
}
}
else
{
uint8_t v_tag_1601_; 
lean_dec_ref(v_a_1584_);
v_tag_1601_ = 1;
struct lean_results_1 _res = {v___y_1590_, v_tag_1601_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg___boxed(lean_object* v_a_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_){
_start:
{
lean_object* v_res_1608_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg(v_a_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_);
v_res_1608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1608_, 0, _res.v0);
}
lean_dec(v___y_1606_);
lean_dec_ref(v___y_1605_);
lean_dec(v___y_1604_);
lean_dec_ref(v___y_1603_);
return v_res_1608_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__11(void){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; 
v___x_1628_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__8));
v___x_1629_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__10));
v___x_1630_ = l_Lean_Name_append(v___x_1629_, v___x_1628_);
return v___x_1630_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__13(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__12));
v___x_1633_ = l_Lean_stringToMessageData(v___x_1632_);
return v___x_1633_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__15(void){
_start:
{
lean_object* v___x_1635_; lean_object* v___x_1636_; 
v___x_1635_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__14));
v___x_1636_ = l_Lean_stringToMessageData(v___x_1635_);
return v___x_1636_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__17(void){
_start:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1638_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__16));
v___x_1639_ = l_Lean_stringToMessageData(v___x_1638_);
return v___x_1639_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__19(void){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; 
v___x_1641_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__18));
v___x_1642_ = l_Lean_stringToMessageData(v___x_1641_);
return v___x_1642_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__21(void){
_start:
{
lean_object* v___x_1644_; lean_object* v___x_1645_; 
v___x_1644_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__20));
v___x_1645_ = l_Lean_stringToMessageData(v___x_1644_);
return v___x_1645_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__23(void){
_start:
{
lean_object* v___x_1647_; lean_object* v___x_1648_; 
v___x_1647_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__22));
v___x_1648_ = l_Lean_stringToMessageData(v___x_1647_);
return v___x_1648_;
}
}
static lean_object* _init_l_Lean_Meta_rwMatcher___closed__25(void){
_start:
{
lean_object* v___x_1650_; lean_object* v___x_1651_; 
v___x_1650_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__24));
v___x_1651_ = l_Lean_stringToMessageData(v___x_1650_);
return v___x_1651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_rwMatcher(lean_object* v_altIdx_1654_, lean_object* v_e_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_){
_start:
{
lean_object* v___y_1662_; lean_object* v___x_1674_; uint8_t v___x_1675_; 
v___x_1674_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__2));
v___x_1675_ = l_Lean_Expr_isAppOf(v_e_1655_, v___x_1674_);
if (v___x_1675_ == 0)
{
lean_object* v___x_1676_; uint8_t v___x_1677_; 
v___x_1676_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__4));
v___x_1677_ = l_Lean_Expr_isAppOf(v_e_1655_, v___x_1676_);
if (v___x_1677_ == 0)
{
lean_object* v___x_1678_; uint8_t v___x_1679_; lean_object* v___y_1689_; lean_object* v_proof_1690_; lean_object* v___y_1697_; uint8_t v___y_1698_; uint8_t v___x_1699_; 
v___x_1678_ = lean_box(0);
v___x_1679_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_rwMatcher_spec__2___redArg(v_e_1655_, v_a_1659_);
v___y_1697_ = _res.v0;
v___y_1698_ = _res.v1;
}
v___x_1699_ = lean_unbox(v___y_1697_);
lean_dec(v___y_1697_);
if (v___x_1699_ == 0)
{
lean_object* v_toCold_1700_; lean_object* v_options_1701_; uint8_t v_hasTrace_1702_; 
v_toCold_1700_ = lean_ctor_get(v_a_1658_, 0);
v_options_1701_ = lean_ctor_get(v_toCold_1700_, 2);
v_hasTrace_1702_ = lean_ctor_get_uint8(v_options_1701_, sizeof(void*)*1);
if (v_hasTrace_1702_ == 0)
{
goto v___jp_1680_;
}
else
{
lean_object* v_inheritedTraceOptions_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; 
v_inheritedTraceOptions_1703_ = lean_ctor_get(v_toCold_1700_, 11);
v___x_1704_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__8));
v___x_1705_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_1706_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1703_, v_options_1701_, v___x_1705_);
if (v___x_1706_ == 0)
{
goto v___jp_1680_;
}
else
{
lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___y_1710_; uint8_t v___y_1711_; 
v___x_1707_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__13, &l_Lean_Meta_rwMatcher___closed__13_once, _init_l_Lean_Meta_rwMatcher___closed__13);
lean_inc_ref(v_e_1655_);
v___x_1708_ = l_Lean_indentExpr(v_e_1655_);
v___x_1709_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1709_, 0, v___x_1707_);
lean_ctor_set(v___x_1709_, 1, v___x_1708_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1704_, v___x_1709_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1710_ = _res.v0;
v___y_1711_ = _res.v1;
}
if (v___y_1711_ == 0)
{
lean_dec(v___y_1710_);
goto v___jp_1680_;
}
else
{
uint8_t v_tag_1712_; 
lean_dec_ref(v_e_1655_);
v_tag_1712_ = 1;
struct lean_results_1 _res = {v___y_1710_, v_tag_1712_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1713_ = l_Lean_Expr_getAppFn(v_e_1655_);
v___x_1714_ = l_Lean_Expr_constName_x21(v___x_1713_);
lean_inc(v___x_1714_);
v___x_1715_ = lean_get_congr_match_equations_for(v___x_1714_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
if (lean_ptr_tag(v___x_1715_) == 0)
{
lean_object* v_a_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_2120_; 
v_a_1716_ = lean_ctor_get(v___x_1715_, 0);
v_isSharedCheck_2120_ = !lean_is_exclusive(v___x_1715_);
if (v_isSharedCheck_2120_ == 0)
{
v___x_1718_ = v___x_1715_;
v_isShared_1719_ = v_isSharedCheck_2120_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_a_1716_);
lean_dec(v___x_1715_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_2120_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
lean_object* v___x_1720_; uint8_t v___x_1721_; 
v___x_1720_ = lean_array_get_size(v_a_1716_);
v___x_1721_ = lean_nat_dec_lt(v_altIdx_1654_, v___x_1720_);
if (v___x_1721_ == 0)
{
lean_object* v_toCold_1722_; lean_object* v_options_1723_; uint8_t v_hasTrace_1724_; 
lean_dec(v_a_1716_);
lean_dec_ref(v___x_1713_);
v_toCold_1722_ = lean_ctor_get(v_a_1658_, 0);
v_options_1723_ = lean_ctor_get(v_toCold_1722_, 2);
v_hasTrace_1724_ = lean_ctor_get_uint8(v_options_1723_, sizeof(void*)*1);
if (v_hasTrace_1724_ == 0)
{
lean_del_object(v___x_1718_);
lean_dec(v___x_1714_);
goto v___jp_1684_;
}
else
{
lean_object* v_inheritedTraceOptions_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; uint8_t v___x_1728_; 
v_inheritedTraceOptions_1725_ = lean_ctor_get(v_toCold_1722_, 11);
v___x_1726_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__8));
v___x_1727_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_1728_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1725_, v_options_1723_, v___x_1727_);
if (v___x_1728_ == 0)
{
lean_del_object(v___x_1718_);
lean_dec(v___x_1714_);
goto v___jp_1684_;
}
else
{
lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1732_; 
v___x_1729_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__15, &l_Lean_Meta_rwMatcher___closed__15_once, _init_l_Lean_Meta_rwMatcher___closed__15);
v___x_1730_ = l_Nat_reprFast(v_altIdx_1654_);
if (v_isShared_1719_ == 0)
{
lean_ctor_set_tag(v___x_1718_, 3);
lean_ctor_set(v___x_1718_, 0, v___x_1730_);
v___x_1732_ = v___x_1718_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1730_);
v___x_1732_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___y_1745_; uint8_t v___y_1746_; 
v___x_1733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1733_, 0, v___x_1732_);
v___x_1734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1734_, 0, v___x_1729_);
lean_ctor_set(v___x_1734_, 1, v___x_1733_);
v___x_1735_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__17, &l_Lean_Meta_rwMatcher___closed__17_once, _init_l_Lean_Meta_rwMatcher___closed__17);
v___x_1736_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1736_, 0, v___x_1734_);
lean_ctor_set(v___x_1736_, 1, v___x_1735_);
v___x_1737_ = l_Nat_reprFast(v___x_1720_);
v___x_1738_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1737_);
v___x_1739_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1739_, 0, v___x_1738_);
v___x_1740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1736_);
lean_ctor_set(v___x_1740_, 1, v___x_1739_);
v___x_1741_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__19, &l_Lean_Meta_rwMatcher___closed__19_once, _init_l_Lean_Meta_rwMatcher___closed__19);
v___x_1742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1740_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
v___x_1743_ = l_Lean_MessageData_ofConstName(v___x_1714_, v___x_1721_);
v___x_1744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1742_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1726_, v___x_1744_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1745_ = _res.v0;
v___y_1746_ = _res.v1;
}
if (v___y_1746_ == 0)
{
lean_dec(v___y_1745_);
goto v___jp_1684_;
}
else
{
uint8_t v_tag_1747_; 
lean_dec_ref(v_e_1655_);
v_tag_1747_ = 1;
struct lean_results_1 _res = {v___y_1745_, v_tag_1747_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___f_1751_; lean_object* v___x_1752_; lean_object* v_a_1754_; lean_object* v___y_1778_; uint8_t v___y_1781_; lean_object* v___y_1782_; lean_object* v___y_1783_; lean_object* v___y_1784_; lean_object* v___y_1785_; lean_object* v___y_1786_; lean_object* v___y_1787_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; uint8_t v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v_a_1816_; uint8_t v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; size_t v___y_1836_; lean_object* v___y_1837_; lean_object* v___y_1838_; lean_object* v___y_1839_; lean_object* v___y_1840_; lean_object* v___y_1841_; lean_object* v___y_1854_; size_t v___y_1855_; lean_object* v___y_1856_; uint8_t v_fst_1857_; lean_object* v_fst_1858_; lean_object* v_snd_1859_; lean_object* v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; uint8_t v___y_1883_; lean_object* v___y_1884_; lean_object* v___y_1885_; lean_object* v___y_1886_; lean_object* v___y_1887_; lean_object* v_a_1888_; uint8_t v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v_a_1903_; uint8_t v___y_1908_; lean_object* v___y_1909_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v___y_1912_; lean_object* v___y_1913_; uint8_t v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v_a_1929_; uint8_t v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v_a_1947_; uint8_t v___y_1950_; lean_object* v___y_1951_; lean_object* v___y_1952_; lean_object* v___y_1953_; lean_object* v___y_1954_; lean_object* v___y_1955_; lean_object* v___y_1966_; uint8_t v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___y_2033_; uint8_t v___x_2116_; 
lean_dec(v___x_1714_);
v___x_1749_ = lean_array_get(v___x_1678_, v_a_1716_, v_altIdx_1654_);
lean_dec(v_a_1716_);
v___x_1750_ = lean_box(v___x_1677_);
lean_inc_ref(v_e_1655_);
lean_inc_n(v___x_1749_, 2);
v___f_1751_ = lean_alloc_closure((void*)(l_Lean_Meta_rwMatcher___lam__1___boxed), 9, 3);
lean_closure_set(v___f_1751_, 0, v___x_1749_);
lean_closure_set(v___f_1751_, 1, v___x_1750_);
lean_closure_set(v___f_1751_, 2, v_e_1655_);
v___x_1752_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__8));
v___x_2030_ = l_Lean_Expr_constLevels_x21(v___x_1713_);
lean_dec_ref(v___x_1713_);
v___x_2031_ = l_Lean_mkConst(v___x_1749_, v___x_2030_);
v___x_2116_ = l_Lean_Expr_isApp(v_e_1655_);
if (v___x_2116_ == 0)
{
lean_object* v___x_2117_; 
v___x_2117_ = ((lean_object*)(l_Lean_Meta_rwMatcher___closed__26));
v___y_2033_ = v___x_2117_;
goto v___jp_2032_;
}
else
{
lean_object* v___x_2118_; lean_object* v___x_2119_; 
v___x_2118_ = l_Lean_Expr_getAppNumArgs(v_e_1655_);
v___x_2119_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2118_, v_e_1655_);
lean_dec(v___x_2118_);
v___y_2033_ = v___x_2119_;
goto v___jp_2032_;
}
v___jp_1753_:
{
uint8_t v___x_1755_; 
v___x_1755_ = l_Lean_Exception_isInterrupt(v_a_1754_);
if (v___x_1755_ == 0)
{
uint8_t v___x_1756_; 
lean_inc_ref(v_a_1754_);
v___x_1756_ = l_Lean_Exception_isRuntime(v_a_1754_);
if (v___x_1756_ == 0)
{
lean_object* v_toCold_1757_; lean_object* v_options_1758_; uint8_t v_hasTrace_1759_; 
v_toCold_1757_ = lean_ctor_get(v_a_1658_, 0);
v_options_1758_ = lean_ctor_get(v_toCold_1757_, 2);
v_hasTrace_1759_ = lean_ctor_get_uint8(v_options_1758_, sizeof(void*)*1);
if (v_hasTrace_1759_ == 0)
{
lean_dec_ref(v_a_1754_);
lean_dec(v___x_1749_);
goto v___jp_1694_;
}
else
{
lean_object* v_inheritedTraceOptions_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_inheritedTraceOptions_1760_ = lean_ctor_get(v_toCold_1757_, 11);
v___x_1761_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_1762_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1760_, v_options_1758_, v___x_1761_);
if (v___x_1762_ == 0)
{
lean_dec_ref(v_a_1754_);
lean_dec(v___x_1749_);
goto v___jp_1694_;
}
else
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___y_1771_; uint8_t v___y_1772_; 
v___x_1763_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__21, &l_Lean_Meta_rwMatcher___closed__21_once, _init_l_Lean_Meta_rwMatcher___closed__21);
v___x_1764_ = l_Lean_MessageData_ofConstName(v___x_1749_, v___x_1677_);
v___x_1765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1765_, 0, v___x_1763_);
lean_ctor_set(v___x_1765_, 1, v___x_1764_);
v___x_1766_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__23, &l_Lean_Meta_rwMatcher___closed__23_once, _init_l_Lean_Meta_rwMatcher___closed__23);
v___x_1767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1765_);
lean_ctor_set(v___x_1767_, 1, v___x_1766_);
v___x_1768_ = l_Lean_Exception_toMessageData(v_a_1754_);
lean_dec_ref(v_a_1754_);
v___x_1769_ = l_Lean_indentD(v___x_1768_);
v___x_1770_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___x_1767_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1752_, v___x_1770_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1771_ = _res.v0;
v___y_1772_ = _res.v1;
}
if (v___y_1772_ == 0)
{
lean_object* v___x_1773_; 
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__0(v_e_1655_, v___x_1679_, v___y_1771_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1773_, 0, _res.v0);
}
v___y_1662_ = v___x_1773_;
goto v___jp_1661_;
}
else
{
uint8_t v_tag_1774_; 
lean_dec_ref(v_e_1655_);
v_tag_1774_ = 1;
struct lean_results_1 _res = {v___y_1771_, v_tag_1774_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1775_; 
lean_dec(v___x_1749_);
lean_dec_ref(v_e_1655_);
v_tag_1775_ = 1;
struct lean_results_1 _res = {v_a_1754_, v_tag_1775_};
return _res;
}
}
else
{
uint8_t v_tag_1776_; 
lean_dec(v___x_1749_);
lean_dec_ref(v_e_1655_);
v_tag_1776_ = 1;
struct lean_results_1 _res = {v_a_1754_, v_tag_1776_};
return _res;
}
}
v___jp_1777_:
{
if (lean_ptr_tag(v___y_1778_) == 0)
{
lean_dec(v___x_1749_);
lean_dec_ref(v_e_1655_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1778_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1778_);
lean_dec_ref(v___y_1778_);
return _res;
}
else
{
lean_object* v_a_1779_; 
v_a_1779_ = lean_ctor_get(v___y_1778_, 0);
lean_inc(v_a_1779_);
lean_dec_ref_known(v___y_1778_, 1);
v_a_1754_ = v_a_1779_;
goto v___jp_1753_;
}
}
v___jp_1780_:
{
lean_object* v___y_1788_; uint8_t v___y_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___y_1782_, v___y_1785_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_rwMatcher_spec__5___redArg(v___y_1783_, v___y_1785_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1781_ == 0)
{
lean_dec(v___x_1749_);
lean_dec_ref(v_e_1655_);
v___y_1689_ = v___y_1788_;
v_proof_1690_ = v___y_1790_;
goto v___jp_1688_;
}
else
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
lean_inc(v___y_1790_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1790_, v___x_1679_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
lean_dec(v___y_1790_);
lean_dec(v___x_1749_);
lean_dec_ref(v_e_1655_);
v___y_1689_ = v___y_1788_;
v_proof_1690_ = v___y_1792_;
goto v___jp_1688_;
}
else
{
uint8_t v___x_1794_; 
lean_dec(v___y_1788_);
v___x_1794_ = l_Lean_Exception_isInterrupt(v___y_1792_);
if (v___x_1794_ == 0)
{
uint8_t v___x_1795_; 
lean_inc(v___y_1792_);
v___x_1795_ = l_Lean_Exception_isRuntime(v___y_1792_);
if (v___x_1795_ == 0)
{
lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___y_1806_; uint8_t v___y_1807_; 
v___x_1796_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__1, &l_Lean_Meta_rwMatcher___lam__2___closed__1_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__1);
v___x_1797_ = l_Lean_MessageData_ofExpr(v___y_1790_);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
v___x_1799_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__3, &l_Lean_Meta_rwMatcher___lam__2___closed__3_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__3);
v___x_1800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1800_, 0, v___x_1798_);
lean_ctor_set(v___x_1800_, 1, v___x_1799_);
v___x_1801_ = l_Lean_Exception_toMessageData(v___y_1792_);
lean_dec(v___y_1792_);
v___x_1802_ = l_Lean_indentD(v___x_1801_);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1800_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__5, &l_Lean_Meta_rwMatcher___lam__2___closed__5_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__5);
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1803_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1805_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
v___y_1806_ = _res.v0;
v___y_1807_ = _res.v1;
}
v_a_1754_ = v___y_1806_;
goto v___jp_1753_;
}
else
{
lean_dec(v___y_1790_);
v_a_1754_ = v___y_1792_;
goto v___jp_1753_;
}
}
else
{
lean_dec(v___y_1790_);
v_a_1754_ = v___y_1792_;
goto v___jp_1753_;
}
}
}
}
v___jp_1808_:
{
lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; 
v___x_1817_ = lean_array_get_size(v_a_1816_);
v___x_1818_ = lean_unsigned_to_nat(0u);
v___x_1819_ = lean_nat_dec_eq(v___x_1817_, v___x_1818_);
if (v___x_1819_ == 0)
{
lean_object* v___x_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___y_1830_; uint8_t v___y_1831_; 
lean_dec_ref(v___y_1815_);
lean_dec_ref(v___y_1814_);
v___x_1820_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__7, &l_Lean_Meta_rwMatcher___lam__2___closed__7_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__7);
lean_inc(v___x_1749_);
v___x_1821_ = l_Lean_MessageData_ofConstName(v___x_1749_, v___x_1819_);
v___x_1822_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1822_, 0, v___x_1820_);
lean_ctor_set(v___x_1822_, 1, v___x_1821_);
v___x_1823_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__9, &l_Lean_Meta_rwMatcher___lam__2___closed__9_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__9);
v___x_1824_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1822_);
lean_ctor_set(v___x_1824_, 1, v___x_1823_);
v___x_1825_ = lean_array_to_list(v_a_1816_);
v___x_1826_ = lean_box(0);
v___x_1827_ = l_List_mapTR_loop___at___00Lean_Meta_rwMatcher_spec__7(v___x_1825_, v___x_1826_);
v___x_1828_ = l_Lean_MessageData_ofList(v___x_1827_);
v___x_1829_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1829_, 0, v___x_1824_);
lean_ctor_set(v___x_1829_, 1, v___x_1828_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1829_, v___y_1809_, v___y_1813_, v___y_1811_, v___y_1810_);
v___y_1830_ = _res.v0;
v___y_1831_ = _res.v1;
}
v_a_1754_ = v___y_1830_;
goto v___jp_1753_;
}
else
{
lean_dec_ref(v_a_1816_);
v___y_1781_ = v___y_1812_;
v___y_1782_ = v___y_1814_;
v___y_1783_ = v___y_1815_;
v___y_1784_ = v___y_1809_;
v___y_1785_ = v___y_1813_;
v___y_1786_ = v___y_1811_;
v___y_1787_ = v___y_1810_;
goto v___jp_1780_;
}
}
v___jp_1832_:
{
lean_object* v___x_1842_; size_t v_sz_1843_; lean_object* v___y_1844_; uint8_t v___y_1845_; 
v___x_1842_ = lean_box(0);
v_sz_1843_ = lean_array_size(v___y_1835_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8(v___y_1835_, v_sz_1843_, v___y_1836_, v___x_1842_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; uint8_t v___x_1849_; 
lean_dec(v___y_1844_);
v___x_1846_ = lean_unsigned_to_nat(0u);
v___x_1847_ = lean_array_get_size(v___y_1835_);
v___x_1848_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__10));
v___x_1849_ = lean_nat_dec_lt(v___x_1846_, v___x_1847_);
if (v___x_1849_ == 0)
{
lean_dec_ref(v___y_1835_);
v___y_1809_ = v___y_1838_;
v___y_1810_ = v___y_1841_;
v___y_1811_ = v___y_1840_;
v___y_1812_ = v___y_1833_;
v___y_1813_ = v___y_1839_;
v___y_1814_ = v___y_1834_;
v___y_1815_ = v___y_1837_;
v_a_1816_ = v___x_1848_;
goto v___jp_1808_;
}
else
{
size_t v___x_1850_; lean_object* v___y_1851_; uint8_t v___y_1852_; 
v___x_1850_ = lean_usize_of_nat(v___x_1847_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_rwMatcher_spec__9(v___y_1835_, v___y_1836_, v___x_1850_, v___x_1848_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_);
v___y_1851_ = _res.v0;
v___y_1852_ = _res.v1;
}
lean_dec_ref(v___y_1835_);
if (v___y_1852_ == 0)
{
v___y_1809_ = v___y_1838_;
v___y_1810_ = v___y_1841_;
v___y_1811_ = v___y_1840_;
v___y_1812_ = v___y_1833_;
v___y_1813_ = v___y_1839_;
v___y_1814_ = v___y_1834_;
v___y_1815_ = v___y_1837_;
v_a_1816_ = v___y_1851_;
goto v___jp_1808_;
}
else
{
lean_dec_ref(v___y_1837_);
lean_dec_ref(v___y_1834_);
v_a_1754_ = v___y_1851_;
goto v___jp_1753_;
}
}
}
else
{
lean_dec_ref(v___y_1837_);
lean_dec_ref(v___y_1835_);
lean_dec_ref(v___y_1834_);
v_a_1754_ = v___y_1844_;
goto v___jp_1753_;
}
}
v___jp_1853_:
{
lean_object* v___y_1864_; uint8_t v___y_1865_; 
lean_inc_ref(v_fst_1858_);
lean_inc_ref(v_e_1655_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_e_1655_, v_fst_1858_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
v___y_1864_ = _res.v0;
v___y_1865_ = _res.v1;
}
if (v___y_1865_ == 0)
{
uint8_t v___x_1866_; 
v___x_1866_ = lean_unbox(v___y_1864_);
lean_dec(v___y_1864_);
if (v___x_1866_ == 0)
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; lean_object* v___y_1880_; uint8_t v___y_1881_; 
lean_dec_ref(v_snd_1859_);
lean_dec_ref(v___y_1856_);
lean_dec_ref(v___y_1854_);
v___x_1867_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__12, &l_Lean_Meta_rwMatcher___lam__2___closed__12_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__12);
v___x_1868_ = l_Lean_MessageData_ofExpr(v_fst_1858_);
v___x_1869_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1869_, 0, v___x_1867_);
lean_ctor_set(v___x_1869_, 1, v___x_1868_);
v___x_1870_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__14, &l_Lean_Meta_rwMatcher___lam__2___closed__14_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__14);
v___x_1871_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1871_, 0, v___x_1869_);
lean_ctor_set(v___x_1871_, 1, v___x_1870_);
lean_inc(v___x_1749_);
v___x_1872_ = l_Lean_MessageData_ofConstName(v___x_1749_, v___x_1677_);
v___x_1873_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___x_1871_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
v___x_1874_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__16, &l_Lean_Meta_rwMatcher___lam__2___closed__16_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__16);
v___x_1875_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1873_);
lean_ctor_set(v___x_1875_, 1, v___x_1874_);
lean_inc_ref(v_e_1655_);
v___x_1876_ = l_Lean_MessageData_ofExpr(v_e_1655_);
v___x_1877_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1877_, 0, v___x_1875_);
lean_ctor_set(v___x_1877_, 1, v___x_1876_);
v___x_1878_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_rwMatcher_spec__8___closed__3);
v___x_1879_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1877_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_1879_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
v___y_1880_ = _res.v0;
v___y_1881_ = _res.v1;
}
v_a_1754_ = v___y_1880_;
goto v___jp_1753_;
}
else
{
lean_dec_ref(v_fst_1858_);
v___y_1833_ = v_fst_1857_;
v___y_1834_ = v_snd_1859_;
v___y_1835_ = v___y_1854_;
v___y_1836_ = v___y_1855_;
v___y_1837_ = v___y_1856_;
v___y_1838_ = v___y_1860_;
v___y_1839_ = v___y_1861_;
v___y_1840_ = v___y_1862_;
v___y_1841_ = v___y_1863_;
goto v___jp_1832_;
}
}
else
{
lean_dec_ref(v_snd_1859_);
lean_dec_ref(v_fst_1858_);
lean_dec_ref(v___y_1856_);
lean_dec_ref(v___y_1854_);
v_a_1754_ = v___y_1864_;
goto v___jp_1753_;
}
}
v___jp_1882_:
{
lean_object* v___x_1889_; double v___x_1890_; double v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; 
v___x_1889_ = lean_io_get_num_heartbeats();
v___x_1890_ = lean_float_of_nat(v___y_1885_);
lean_dec(v___y_1885_);
v___x_1891_ = lean_float_of_nat(v___x_1889_);
lean_dec(v___x_1889_);
v___x_1892_ = lean_box_float(v___x_1890_);
v___x_1893_ = lean_box_float(v___x_1891_);
v___x_1894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1894_, 0, v___x_1892_);
lean_ctor_set(v___x_1894_, 1, v___x_1893_);
v___x_1895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1895_, 0, v_a_1888_);
lean_ctor_set(v___x_1895_, 1, v___x_1894_);
lean_inc_ref(v___y_1884_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12(v___x_1752_, v___x_1679_, v___y_1884_, v___y_1887_, v___y_1883_, v___y_1886_, v___f_1751_, v___x_1895_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1896_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1896_, 0, _res.v0);
}
v___y_1778_ = v___x_1896_;
goto v___jp_1777_;
}
v___jp_1897_:
{
lean_object* v___x_1905_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v_a_1903_);
v___x_1905_ = v___x_1718_;
goto v_reusejp_1904_;
}
else
{
lean_object* v_reuseFailAlloc_1906_; 
v_reuseFailAlloc_1906_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1906_, 0, v_a_1903_);
v___x_1905_ = v_reuseFailAlloc_1906_;
goto v_reusejp_1904_;
}
v_reusejp_1904_:
{
v___y_1883_ = v___y_1898_;
v___y_1884_ = v___y_1899_;
v___y_1885_ = v___y_1900_;
v___y_1886_ = v___y_1902_;
v___y_1887_ = v___y_1901_;
v_a_1888_ = v___x_1905_;
goto v___jp_1882_;
}
}
v___jp_1907_:
{
if (lean_ptr_tag(v___y_1913_) == 0)
{
lean_object* v_a_1914_; lean_object* v___x_1916_; uint8_t v_isShared_1917_; uint8_t v_isSharedCheck_1921_; 
lean_del_object(v___x_1718_);
v_a_1914_ = lean_ctor_get(v___y_1913_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___y_1913_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1916_ = v___y_1913_;
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
else
{
lean_inc(v_a_1914_);
lean_dec(v___y_1913_);
v___x_1916_ = lean_box(0);
v_isShared_1917_ = v_isSharedCheck_1921_;
goto v_resetjp_1915_;
}
v_resetjp_1915_:
{
lean_object* v___x_1919_; 
if (v_isShared_1917_ == 0)
{
lean_ctor_set_tag(v___x_1916_, 1);
v___x_1919_ = v___x_1916_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v_a_1914_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
v___y_1883_ = v___y_1908_;
v___y_1884_ = v___y_1909_;
v___y_1885_ = v___y_1910_;
v___y_1886_ = v___y_1912_;
v___y_1887_ = v___y_1911_;
v_a_1888_ = v___x_1919_;
goto v___jp_1882_;
}
}
}
else
{
lean_object* v_a_1922_; 
v_a_1922_ = lean_ctor_get(v___y_1913_, 0);
lean_inc(v_a_1922_);
lean_dec_ref_known(v___y_1913_, 1);
v___y_1898_ = v___y_1908_;
v___y_1899_ = v___y_1909_;
v___y_1900_ = v___y_1910_;
v___y_1901_ = v___y_1911_;
v___y_1902_ = v___y_1912_;
v_a_1903_ = v_a_1922_;
goto v___jp_1897_;
}
}
v___jp_1923_:
{
lean_object* v___x_1930_; double v___x_1931_; double v___x_1932_; double v___x_1933_; double v___x_1934_; double v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1930_ = lean_io_mono_nanos_now();
v___x_1931_ = lean_float_of_nat(v___y_1926_);
lean_dec(v___y_1926_);
v___x_1932_ = lean_float_of_bits(4741671816366391296ULL);
v___x_1933_ = lean_float_div(v___x_1931_, v___x_1932_);
v___x_1934_ = lean_float_of_nat(v___x_1930_);
lean_dec(v___x_1930_);
v___x_1935_ = lean_float_div(v___x_1934_, v___x_1932_);
v___x_1936_ = lean_box_float(v___x_1933_);
v___x_1937_ = lean_box_float(v___x_1935_);
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v___x_1936_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
v___x_1939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1939_, 0, v_a_1929_);
lean_ctor_set(v___x_1939_, 1, v___x_1938_);
lean_inc_ref(v___y_1925_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12(v___x_1752_, v___x_1679_, v___y_1925_, v___y_1928_, v___y_1924_, v___y_1927_, v___f_1751_, v___x_1939_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1940_, 0, _res.v0);
}
v___y_1778_ = v___x_1940_;
goto v___jp_1777_;
}
v___jp_1941_:
{
lean_object* v___x_1948_; 
v___x_1948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1948_, 0, v_a_1947_);
v___y_1924_ = v___y_1942_;
v___y_1925_ = v___y_1944_;
v___y_1926_ = v___y_1943_;
v___y_1927_ = v___y_1946_;
v___y_1928_ = v___y_1945_;
v_a_1929_ = v___x_1948_;
goto v___jp_1923_;
}
v___jp_1949_:
{
if (lean_ptr_tag(v___y_1955_) == 0)
{
lean_object* v_a_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1963_; 
v_a_1956_ = lean_ctor_get(v___y_1955_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___y_1955_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1958_ = v___y_1955_;
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_a_1956_);
lean_dec(v___y_1955_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1963_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 1);
v___x_1961_ = v___x_1958_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_a_1956_);
v___x_1961_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
v___y_1924_ = v___y_1950_;
v___y_1925_ = v___y_1952_;
v___y_1926_ = v___y_1951_;
v___y_1927_ = v___y_1954_;
v___y_1928_ = v___y_1953_;
v_a_1929_ = v___x_1961_;
goto v___jp_1923_;
}
}
}
else
{
lean_object* v_a_1964_; 
v_a_1964_ = lean_ctor_get(v___y_1955_, 0);
lean_inc(v_a_1964_);
lean_dec_ref_known(v___y_1955_, 1);
v___y_1942_ = v___y_1950_;
v___y_1943_ = v___y_1951_;
v___y_1944_ = v___y_1952_;
v___y_1945_ = v___y_1953_;
v___y_1946_ = v___y_1954_;
v_a_1947_ = v_a_1964_;
goto v___jp_1941_;
}
}
v___jp_1965_:
{
lean_object* v___y_1972_; uint8_t v___y_1973_; lean_object* v___x_1974_; uint8_t v___x_1975_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_rwMatcher_spec__10___redArg(v_a_1659_);
v___y_1972_ = _res.v0;
v___y_1973_ = _res.v1;
}
v___x_1974_ = l_Lean_trace_profiler_useHeartbeats;
v___x_1975_ = l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(v___y_1969_, v___x_1974_);
if (v___x_1975_ == 0)
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
lean_del_object(v___x_1718_);
v___x_1976_ = lean_io_mono_nanos_now();
v___x_1977_ = lean_infer_type(v___y_1971_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
if (lean_ptr_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; uint8_t v___x_1979_; lean_object* v___y_1980_; uint8_t v___y_1981_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_a_1978_);
lean_dec_ref_known(v___x_1977_, 1);
v___x_1979_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_1978_, v___x_1979_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1980_ = _res.v0;
v___y_1981_ = _res.v1;
}
if (v___y_1981_ == 0)
{
lean_object* v_snd_1982_; lean_object* v_fst_1983_; lean_object* v_snd_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2000_; 
v_snd_1982_ = lean_ctor_get(v___y_1980_, 1);
lean_inc(v_snd_1982_);
v_fst_1983_ = lean_ctor_get(v___y_1980_, 0);
lean_inc(v_fst_1983_);
lean_dec(v___y_1980_);
v_snd_1984_ = lean_ctor_get(v_snd_1982_, 1);
v_isSharedCheck_2000_ = !lean_is_exclusive(v_snd_1982_);
if (v_isSharedCheck_2000_ == 0)
{
lean_object* v_unused_2001_; 
v_unused_2001_ = lean_ctor_get(v_snd_1982_, 0);
lean_dec(v_unused_2001_);
v___x_1986_ = v_snd_1982_;
v_isShared_1987_ = v_isSharedCheck_2000_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_snd_1984_);
lean_dec(v_snd_1982_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2000_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; uint8_t v___x_1989_; 
v___x_1988_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_1989_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1970_, v___y_1969_, v___x_1988_);
if (v___x_1989_ == 0)
{
lean_object* v___x_1990_; lean_object* v___x_1991_; 
lean_del_object(v___x_1986_);
v___x_1990_ = lean_box(0);
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__2(v___x_1679_, v___y_1966_, v_fst_1983_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_1984_, v___x_1990_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1991_, 0, _res.v0);
}
lean_dec(v_snd_1984_);
v___y_1950_ = v___y_1967_;
v___y_1951_ = v___x_1976_;
v___y_1952_ = v___y_1968_;
v___y_1953_ = v___y_1969_;
v___y_1954_ = v___y_1972_;
v___y_1955_ = v___x_1991_;
goto v___jp_1949_;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1992_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__25, &l_Lean_Meta_rwMatcher___closed__25_once, _init_l_Lean_Meta_rwMatcher___closed__25);
lean_inc(v_snd_1984_);
v___x_1993_ = l_Lean_indentExpr(v_snd_1984_);
if (v_isShared_1987_ == 0)
{
lean_ctor_set_tag(v___x_1986_, 8);
lean_ctor_set(v___x_1986_, 1, v___x_1993_);
lean_ctor_set(v___x_1986_, 0, v___x_1992_);
v___x_1995_ = v___x_1986_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v___x_1992_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v___x_1993_);
v___x_1995_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___y_1996_; uint8_t v___y_1997_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1752_, v___x_1995_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
if (v___y_1997_ == 0)
{
lean_object* v___x_1998_; 
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__2(v___x_1679_, v___y_1966_, v_fst_1983_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_1984_, v___y_1996_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1998_, 0, _res.v0);
}
lean_dec(v_snd_1984_);
v___y_1950_ = v___y_1967_;
v___y_1951_ = v___x_1976_;
v___y_1952_ = v___y_1968_;
v___y_1953_ = v___y_1969_;
v___y_1954_ = v___y_1972_;
v___y_1955_ = v___x_1998_;
goto v___jp_1949_;
}
else
{
lean_dec(v_snd_1984_);
lean_dec(v_fst_1983_);
lean_dec_ref(v___y_1966_);
v___y_1942_ = v___y_1967_;
v___y_1943_ = v___x_1976_;
v___y_1944_ = v___y_1968_;
v___y_1945_ = v___y_1969_;
v___y_1946_ = v___y_1972_;
v_a_1947_ = v___y_1996_;
goto v___jp_1941_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1966_);
v___y_1942_ = v___y_1967_;
v___y_1943_ = v___x_1976_;
v___y_1944_ = v___y_1968_;
v___y_1945_ = v___y_1969_;
v___y_1946_ = v___y_1972_;
v_a_1947_ = v___y_1980_;
goto v___jp_1941_;
}
}
else
{
lean_object* v_a_2002_; 
lean_dec_ref(v___y_1966_);
v_a_2002_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_a_2002_);
lean_dec_ref_known(v___x_1977_, 1);
v___y_1942_ = v___y_1967_;
v___y_1943_ = v___x_1976_;
v___y_1944_ = v___y_1968_;
v___y_1945_ = v___y_1969_;
v___y_1946_ = v___y_1972_;
v_a_1947_ = v_a_2002_;
goto v___jp_1941_;
}
}
else
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = lean_io_get_num_heartbeats();
v___x_2004_ = lean_infer_type(v___y_1971_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
if (lean_ptr_tag(v___x_2004_) == 0)
{
lean_object* v_a_2005_; uint8_t v___x_2006_; lean_object* v___y_2007_; uint8_t v___y_2008_; 
v_a_2005_ = lean_ctor_get(v___x_2004_, 0);
lean_inc(v_a_2005_);
lean_dec_ref_known(v___x_2004_, 1);
v___x_2006_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2005_, v___x_2006_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
if (v___y_2008_ == 0)
{
lean_object* v_snd_2009_; lean_object* v_fst_2010_; lean_object* v_snd_2011_; lean_object* v___x_2013_; uint8_t v_isShared_2014_; uint8_t v_isSharedCheck_2027_; 
v_snd_2009_ = lean_ctor_get(v___y_2007_, 1);
lean_inc(v_snd_2009_);
v_fst_2010_ = lean_ctor_get(v___y_2007_, 0);
lean_inc(v_fst_2010_);
lean_dec(v___y_2007_);
v_snd_2011_ = lean_ctor_get(v_snd_2009_, 1);
v_isSharedCheck_2027_ = !lean_is_exclusive(v_snd_2009_);
if (v_isSharedCheck_2027_ == 0)
{
lean_object* v_unused_2028_; 
v_unused_2028_ = lean_ctor_get(v_snd_2009_, 0);
lean_dec(v_unused_2028_);
v___x_2013_ = v_snd_2009_;
v_isShared_2014_ = v_isSharedCheck_2027_;
goto v_resetjp_2012_;
}
else
{
lean_inc(v_snd_2011_);
lean_dec(v_snd_2009_);
v___x_2013_ = lean_box(0);
v_isShared_2014_ = v_isSharedCheck_2027_;
goto v_resetjp_2012_;
}
v_resetjp_2012_:
{
lean_object* v___x_2015_; uint8_t v___x_2016_; 
v___x_2015_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_2016_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v___y_1970_, v___y_1969_, v___x_2015_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; lean_object* v___x_2018_; 
lean_del_object(v___x_2013_);
v___x_2017_ = lean_box(0);
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__3(v___x_1679_, v___y_1966_, v_fst_2010_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_2011_, v___x_2017_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_2018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2018_, 0, _res.v0);
}
lean_dec(v_snd_2011_);
v___y_1908_ = v___y_1967_;
v___y_1909_ = v___y_1968_;
v___y_1910_ = v___x_2003_;
v___y_1911_ = v___y_1969_;
v___y_1912_ = v___y_1972_;
v___y_1913_ = v___x_2018_;
goto v___jp_1907_;
}
else
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2019_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__25, &l_Lean_Meta_rwMatcher___closed__25_once, _init_l_Lean_Meta_rwMatcher___closed__25);
lean_inc(v_snd_2011_);
v___x_2020_ = l_Lean_indentExpr(v_snd_2011_);
if (v_isShared_2014_ == 0)
{
lean_ctor_set_tag(v___x_2013_, 8);
lean_ctor_set(v___x_2013_, 1, v___x_2020_);
lean_ctor_set(v___x_2013_, 0, v___x_2019_);
v___x_2022_ = v___x_2013_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2026_; 
v_reuseFailAlloc_2026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2026_, 0, v___x_2019_);
lean_ctor_set(v_reuseFailAlloc_2026_, 1, v___x_2020_);
v___x_2022_ = v_reuseFailAlloc_2026_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
lean_object* v___y_2023_; uint8_t v___y_2024_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1752_, v___x_2022_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___x_2025_; 
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__3(v___x_1679_, v___y_1966_, v_fst_2010_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_2011_, v___y_2023_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_2025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2025_, 0, _res.v0);
}
lean_dec(v_snd_2011_);
v___y_1908_ = v___y_1967_;
v___y_1909_ = v___y_1968_;
v___y_1910_ = v___x_2003_;
v___y_1911_ = v___y_1969_;
v___y_1912_ = v___y_1972_;
v___y_1913_ = v___x_2025_;
goto v___jp_1907_;
}
else
{
lean_dec(v_snd_2011_);
lean_dec(v_fst_2010_);
lean_dec_ref(v___y_1966_);
v___y_1898_ = v___y_1967_;
v___y_1899_ = v___y_1968_;
v___y_1900_ = v___x_2003_;
v___y_1901_ = v___y_1969_;
v___y_1902_ = v___y_1972_;
v_a_1903_ = v___y_2023_;
goto v___jp_1897_;
}
}
}
}
}
else
{
lean_dec_ref(v___y_1966_);
v___y_1898_ = v___y_1967_;
v___y_1899_ = v___y_1968_;
v___y_1900_ = v___x_2003_;
v___y_1901_ = v___y_1969_;
v___y_1902_ = v___y_1972_;
v_a_1903_ = v___y_2007_;
goto v___jp_1897_;
}
}
else
{
lean_object* v_a_2029_; 
lean_dec_ref(v___y_1966_);
v_a_2029_ = lean_ctor_get(v___x_2004_, 0);
lean_inc(v_a_2029_);
lean_dec_ref_known(v___x_2004_, 1);
v___y_1898_ = v___y_1967_;
v___y_1899_ = v___y_1968_;
v___y_1900_ = v___x_2003_;
v___y_1901_ = v___y_1969_;
v___y_1902_ = v___y_1972_;
v_a_1903_ = v_a_2029_;
goto v___jp_1897_;
}
}
}
v___jp_2032_:
{
lean_object* v_toCold_2034_; lean_object* v_options_2035_; lean_object* v_inheritedTraceOptions_2036_; uint8_t v_hasTrace_2037_; lean_object* v___x_2038_; 
v_toCold_2034_ = lean_ctor_get(v_a_1658_, 0);
v_options_2035_ = lean_ctor_get(v_toCold_2034_, 2);
v_inheritedTraceOptions_2036_ = lean_ctor_get(v_toCold_2034_, 11);
v_hasTrace_2037_ = lean_ctor_get_uint8(v_options_2035_, sizeof(void*)*1);
v___x_2038_ = l_Lean_mkAppN(v___x_2031_, v___y_2033_);
lean_dec_ref(v___y_2033_);
if (v_hasTrace_2037_ == 0)
{
lean_object* v___x_2039_; 
lean_dec_ref(v___f_1751_);
lean_del_object(v___x_1718_);
lean_inc_ref(v___x_2038_);
v___x_2039_ = lean_infer_type(v___x_2038_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
if (lean_ptr_tag(v___x_2039_) == 0)
{
lean_object* v_a_2040_; uint8_t v___x_2041_; lean_object* v___y_2042_; uint8_t v___y_2043_; 
v_a_2040_ = lean_ctor_get(v___x_2039_, 0);
lean_inc(v_a_2040_);
lean_dec_ref_known(v___x_2039_, 1);
v___x_2041_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2040_, v___x_2041_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2042_ = _res.v0;
v___y_2043_ = _res.v1;
}
if (v___y_2043_ == 0)
{
lean_object* v_snd_2044_; lean_object* v_fst_2045_; lean_object* v___x_2047_; uint8_t v_isShared_2048_; uint8_t v_isSharedCheck_2083_; 
v_snd_2044_ = lean_ctor_get(v___y_2042_, 1);
v_fst_2045_ = lean_ctor_get(v___y_2042_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v___y_2042_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2047_ = v___y_2042_;
v_isShared_2048_ = v_isSharedCheck_2083_;
goto v_resetjp_2046_;
}
else
{
lean_inc(v_snd_2044_);
lean_inc(v_fst_2045_);
lean_dec(v___y_2042_);
v___x_2047_ = lean_box(0);
v_isShared_2048_ = v_isSharedCheck_2083_;
goto v_resetjp_2046_;
}
v_resetjp_2046_:
{
lean_object* v_snd_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2081_; 
v_snd_2049_ = lean_ctor_get(v_snd_2044_, 1);
v_isSharedCheck_2081_ = !lean_is_exclusive(v_snd_2044_);
if (v_isSharedCheck_2081_ == 0)
{
lean_object* v_unused_2082_; 
v_unused_2082_ = lean_ctor_get(v_snd_2044_, 0);
lean_dec(v_unused_2082_);
v___x_2051_ = v_snd_2044_;
v_isShared_2052_ = v_isSharedCheck_2081_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_snd_2049_);
lean_dec(v_snd_2044_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2081_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
lean_object* v___x_2053_; size_t v_sz_2054_; size_t v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; 
v___x_2053_ = l_Lean_mkAppN(v___x_2038_, v_fst_2045_);
v_sz_2054_ = lean_array_size(v_fst_2045_);
v___x_2055_ = ((size_t)0ULL);
v___x_2056_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_rwMatcher_spec__4(v_sz_2054_, v___x_2055_, v_fst_2045_);
v___x_2057_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__18));
v___x_2058_ = lean_unsigned_to_nat(4u);
v___x_2059_ = l_Lean_Expr_isAppOfArity(v_snd_2049_, v___x_2057_, v___x_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; lean_object* v___x_2061_; uint8_t v___x_2062_; 
v___x_2060_ = ((lean_object*)(l_Lean_Meta_rwMatcher___lam__2___closed__20));
v___x_2061_ = lean_unsigned_to_nat(3u);
v___x_2062_ = l_Lean_Expr_isAppOfArity(v_snd_2049_, v___x_2060_, v___x_2061_);
if (v___x_2062_ == 0)
{
lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2066_; 
lean_dec_ref(v___x_2056_);
lean_dec_ref(v___x_2053_);
lean_dec(v_snd_2049_);
v___x_2063_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__22, &l_Lean_Meta_rwMatcher___lam__2___closed__22_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__22);
lean_inc(v___x_1749_);
v___x_2064_ = l_Lean_MessageData_ofConstName(v___x_1749_, v___x_1677_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set_tag(v___x_2051_, 8);
lean_ctor_set(v___x_2051_, 1, v___x_2064_);
lean_ctor_set(v___x_2051_, 0, v___x_2063_);
v___x_2066_ = v___x_2051_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v___x_2063_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v___x_2064_);
v___x_2066_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_obj_once(&l_Lean_Meta_rwMatcher___lam__2___closed__24, &l_Lean_Meta_rwMatcher___lam__2___closed__24_once, _init_l_Lean_Meta_rwMatcher___lam__2___closed__24);
if (v_isShared_2048_ == 0)
{
lean_ctor_set_tag(v___x_2047_, 8);
lean_ctor_set(v___x_2047_, 1, v___x_2067_);
lean_ctor_set(v___x_2047_, 0, v___x_2066_);
v___x_2069_ = v___x_2047_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v___x_2066_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v___x_2067_);
v___x_2069_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
lean_object* v___y_2070_; uint8_t v___y_2071_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v___x_2069_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2070_ = _res.v0;
v___y_2071_ = _res.v1;
}
v_a_1754_ = v___y_2070_;
goto v___jp_1753_;
}
}
}
else
{
lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; 
lean_del_object(v___x_2051_);
lean_del_object(v___x_2047_);
v___x_2074_ = l_Lean_Expr_appFn_x21(v_snd_2049_);
v___x_2075_ = l_Lean_Expr_appArg_x21(v___x_2074_);
lean_dec_ref(v___x_2074_);
v___x_2076_ = l_Lean_Expr_appArg_x21(v_snd_2049_);
lean_dec(v_snd_2049_);
v___y_1854_ = v___x_2056_;
v___y_1855_ = v___x_2055_;
v___y_1856_ = v___x_2053_;
v_fst_1857_ = v___x_1677_;
v_fst_1858_ = v___x_2075_;
v_snd_1859_ = v___x_2076_;
v___y_1860_ = v_a_1656_;
v___y_1861_ = v_a_1657_;
v___y_1862_ = v_a_1658_;
v___y_1863_ = v_a_1659_;
goto v___jp_1853_;
}
}
else
{
lean_object* v___x_2077_; lean_object* v___x_2078_; lean_object* v___x_2079_; lean_object* v___x_2080_; 
lean_del_object(v___x_2051_);
lean_del_object(v___x_2047_);
v___x_2077_ = l_Lean_Expr_appFn_x21(v_snd_2049_);
v___x_2078_ = l_Lean_Expr_appFn_x21(v___x_2077_);
lean_dec_ref(v___x_2077_);
v___x_2079_ = l_Lean_Expr_appArg_x21(v___x_2078_);
lean_dec_ref(v___x_2078_);
v___x_2080_ = l_Lean_Expr_appArg_x21(v_snd_2049_);
lean_dec(v_snd_2049_);
v___y_1854_ = v___x_2056_;
v___y_1855_ = v___x_2055_;
v___y_1856_ = v___x_2053_;
v_fst_1857_ = v___x_1679_;
v_fst_1858_ = v___x_2079_;
v_snd_1859_ = v___x_2080_;
v___y_1860_ = v_a_1656_;
v___y_1861_ = v_a_1657_;
v___y_1862_ = v_a_1658_;
v___y_1863_ = v_a_1659_;
goto v___jp_1853_;
}
}
}
}
else
{
lean_dec_ref(v___x_2038_);
v_a_1754_ = v___y_2042_;
goto v___jp_1753_;
}
}
else
{
lean_object* v_a_2084_; 
lean_dec_ref(v___x_2038_);
v_a_2084_ = lean_ctor_get(v___x_2039_, 0);
lean_inc(v_a_2084_);
lean_dec_ref_known(v___x_2039_, 1);
v_a_1754_ = v_a_2084_;
goto v___jp_1753_;
}
}
else
{
lean_object* v___x_2085_; lean_object* v___x_2086_; uint8_t v___x_2087_; 
v___x_2085_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3___closed__0));
v___x_2086_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__11, &l_Lean_Meta_rwMatcher___closed__11_once, _init_l_Lean_Meta_rwMatcher___closed__11);
v___x_2087_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2036_, v_options_2035_, v___x_2086_);
if (v___x_2087_ == 0)
{
lean_object* v___x_2088_; uint8_t v___x_2089_; 
v___x_2088_ = l_Lean_trace_profiler;
v___x_2089_ = l_Lean_Option_get___at___00Lean_Meta_rwMatcher_spec__11(v_options_2035_, v___x_2088_);
if (v___x_2089_ == 0)
{
lean_object* v___x_2090_; 
lean_dec_ref(v___f_1751_);
lean_del_object(v___x_1718_);
lean_inc_ref(v___x_2038_);
v___x_2090_ = lean_infer_type(v___x_2038_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
if (lean_ptr_tag(v___x_2090_) == 0)
{
lean_object* v_a_2091_; uint8_t v___x_2092_; lean_object* v___y_2093_; uint8_t v___y_2094_; 
v_a_2091_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_a_2091_);
lean_dec_ref_known(v___x_2090_, 1);
v___x_2092_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_2091_, v___x_2092_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2093_ = _res.v0;
v___y_2094_ = _res.v1;
}
if (v___y_2094_ == 0)
{
lean_object* v_snd_2095_; 
v_snd_2095_ = lean_ctor_get(v___y_2093_, 1);
lean_inc(v_snd_2095_);
if (v___x_2087_ == 0)
{
lean_object* v_fst_2096_; lean_object* v_snd_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
v_fst_2096_ = lean_ctor_get(v___y_2093_, 0);
lean_inc(v_fst_2096_);
lean_dec(v___y_2093_);
v_snd_2097_ = lean_ctor_get(v_snd_2095_, 1);
lean_inc(v_snd_2097_);
lean_dec(v_snd_2095_);
v___x_2098_ = lean_box(0);
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__4(v___x_1679_, v___x_2038_, v_fst_2096_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_2097_, v___x_2098_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2099_, 0, _res.v0);
}
lean_dec(v_snd_2097_);
v___y_1778_ = v___x_2099_;
goto v___jp_1777_;
}
else
{
lean_object* v_fst_2100_; lean_object* v_snd_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2113_; 
v_fst_2100_ = lean_ctor_get(v___y_2093_, 0);
lean_inc(v_fst_2100_);
lean_dec(v___y_2093_);
v_snd_2101_ = lean_ctor_get(v_snd_2095_, 1);
v_isSharedCheck_2113_ = !lean_is_exclusive(v_snd_2095_);
if (v_isSharedCheck_2113_ == 0)
{
lean_object* v_unused_2114_; 
v_unused_2114_ = lean_ctor_get(v_snd_2095_, 0);
lean_dec(v_unused_2114_);
v___x_2103_ = v_snd_2095_;
v_isShared_2104_ = v_isSharedCheck_2113_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_snd_2101_);
lean_dec(v_snd_2095_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2113_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2108_; 
v___x_2105_ = lean_obj_once(&l_Lean_Meta_rwMatcher___closed__25, &l_Lean_Meta_rwMatcher___closed__25_once, _init_l_Lean_Meta_rwMatcher___closed__25);
lean_inc(v_snd_2101_);
v___x_2106_ = l_Lean_indentExpr(v_snd_2101_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set_tag(v___x_2103_, 8);
lean_ctor_set(v___x_2103_, 1, v___x_2106_);
lean_ctor_set(v___x_2103_, 0, v___x_2105_);
v___x_2108_ = v___x_2103_;
goto v_reusejp_2107_;
}
else
{
lean_object* v_reuseFailAlloc_2112_; 
v_reuseFailAlloc_2112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2112_, 0, v___x_2105_);
lean_ctor_set(v_reuseFailAlloc_2112_, 1, v___x_2106_);
v___x_2108_ = v_reuseFailAlloc_2112_;
goto v_reusejp_2107_;
}
v_reusejp_2107_:
{
lean_object* v___y_2109_; uint8_t v___y_2110_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_rwMatcher_spec__3(v___x_1752_, v___x_2108_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_2109_ = _res.v0;
v___y_2110_ = _res.v1;
}
if (v___y_2110_ == 0)
{
lean_object* v___x_2111_; 
lean_inc_ref(v_e_1655_);
lean_inc(v___x_1749_);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__4(v___x_1679_, v___x_2038_, v_fst_2100_, v___x_1749_, v_e_1655_, v___x_1677_, v_snd_2101_, v___y_2109_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_2111_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2111_, 0, _res.v0);
}
lean_dec(v_snd_2101_);
v___y_1778_ = v___x_2111_;
goto v___jp_1777_;
}
else
{
lean_dec(v_snd_2101_);
lean_dec(v_fst_2100_);
lean_dec_ref(v___x_2038_);
v_a_1754_ = v___y_2109_;
goto v___jp_1753_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2038_);
v_a_1754_ = v___y_2093_;
goto v___jp_1753_;
}
}
else
{
lean_object* v_a_2115_; 
lean_dec_ref(v___x_2038_);
v_a_2115_ = lean_ctor_get(v___x_2090_, 0);
lean_inc(v_a_2115_);
lean_dec_ref_known(v___x_2090_, 1);
v_a_1754_ = v_a_2115_;
goto v___jp_1753_;
}
}
else
{
lean_inc_ref(v___x_2038_);
v___y_1966_ = v___x_2038_;
v___y_1967_ = v___x_2087_;
v___y_1968_ = v___x_2085_;
v___y_1969_ = v_options_2035_;
v___y_1970_ = v_inheritedTraceOptions_2036_;
v___y_1971_ = v___x_2038_;
goto v___jp_1965_;
}
}
else
{
lean_inc_ref(v___x_2038_);
v___y_1966_ = v___x_2038_;
v___y_1967_ = v___x_2087_;
v___y_1968_ = v___x_2085_;
v___y_1969_ = v_options_2035_;
v___y_1970_ = v_inheritedTraceOptions_2036_;
v___y_1971_ = v___x_2038_;
goto v___jp_1965_;
}
}
}
}
}
}
else
{
lean_object* v_a_2121_; uint8_t v_tag_2122_; 
lean_dec(v___x_1714_);
lean_dec_ref(v___x_1713_);
lean_dec_ref(v_e_1655_);
v_a_2121_ = lean_ctor_get(v___x_1715_, 0);
lean_inc(v_a_2121_);
lean_dec_ref_known(v___x_1715_, 1);
v_tag_2122_ = 1;
struct lean_results_1 _res = {v_a_2121_, v_tag_2122_};
return _res;
}
}
v___jp_1680_:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; uint8_t v_tag_1683_; 
v___x_1681_ = lean_box(0);
v___x_1682_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1682_, 0, v_e_1655_);
lean_ctor_set(v___x_1682_, 1, v___x_1681_);
lean_ctor_set_uint8(v___x_1682_, sizeof(void*)*2, v___x_1679_);
v_tag_1683_ = 0;
struct lean_results_1 _res = {v___x_1682_, v_tag_1683_};
return _res;
}
v___jp_1684_:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; uint8_t v_tag_1687_; 
v___x_1685_ = lean_box(0);
v___x_1686_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1686_, 0, v_e_1655_);
lean_ctor_set(v___x_1686_, 1, v___x_1685_);
lean_ctor_set_uint8(v___x_1686_, sizeof(void*)*2, v___x_1679_);
v_tag_1687_ = 0;
struct lean_results_1 _res = {v___x_1686_, v_tag_1687_};
return _res;
}
v___jp_1688_:
{
lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v_tag_1693_; 
v___x_1691_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1691_, 0, v_proof_1690_);
v___x_1692_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1692_, 0, v___y_1689_);
lean_ctor_set(v___x_1692_, 1, v___x_1691_);
lean_ctor_set_uint8(v___x_1692_, sizeof(void*)*2, v___x_1679_);
v_tag_1693_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1693_};
return _res;
}
v___jp_1694_:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher___lam__0(v_e_1655_, v___x_1679_, v___x_1695_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___x_1696_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1696_, 0, _res.v0);
}
v___y_1662_ = v___x_1696_;
goto v___jp_1661_;
}
}
else
{
goto v___jp_1666_;
}
}
else
{
goto v___jp_1666_;
}
v___jp_1661_:
{
lean_object* v_a_1663_; lean_object* v_a_1664_; uint8_t v_tag_1665_; 
v_a_1663_ = lean_ctor_get(v___y_1662_, 0);
lean_inc(v_a_1663_);
lean_dec_ref(v___y_1662_);
v_a_1664_ = lean_ctor_get(v_a_1663_, 0);
lean_inc(v_a_1664_);
lean_dec(v_a_1663_);
v_tag_1665_ = 0;
struct lean_results_1 _res = {v_a_1664_, v_tag_1665_};
return _res;
}
v___jp_1666_:
{
uint8_t v___x_1667_; lean_object* v___y_1668_; uint8_t v___y_1669_; 
v___x_1667_ = 1;
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg(v_e_1655_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v___x_1670_; lean_object* v___x_1671_; uint8_t v_tag_1672_; 
v___x_1670_ = lean_box(0);
v___x_1671_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1671_, 0, v___y_1668_);
lean_ctor_set(v___x_1671_, 1, v___x_1670_);
lean_ctor_set_uint8(v___x_1671_, sizeof(void*)*2, v___x_1667_);
v_tag_1672_ = 0;
struct lean_results_1 _res = {v___x_1671_, v_tag_1672_};
return _res;
}
else
{
uint8_t v_tag_1673_; 
v_tag_1673_ = 1;
struct lean_results_1 _res = {v___y_1668_, v_tag_1673_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_rwMatcher___boxed(lean_object* v_altIdx_2123_, lean_object* v_e_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_, lean_object* v_a_2128_, lean_object* v_a_2129_){
_start:
{
lean_object* v_res_2130_; 
{
struct lean_results_1 _res = l_Lean_Meta_rwMatcher(v_altIdx_2123_, v_e_2124_, v_a_2125_, v_a_2126_, v_a_2127_, v_a_2128_);
v_res_2130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2130_, 0, _res.v0);
}
lean_dec(v_a_2128_);
lean_dec_ref(v_a_2127_);
lean_dec(v_a_2126_);
lean_dec_ref(v_a_2125_);
lean_dec(v_altIdx_2123_);
return v_res_2130_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0(lean_object* v_inst_2131_, lean_object* v_a_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___redArg(v_a_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0___boxed(lean_object* v_inst_2140_, lean_object* v_a_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
lean_object* v_res_2147_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_rwMatcher_spec__0(v_inst_2140_, v_a_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
return v_res_2147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1(lean_object* v_mvarId_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___redArg(v_mvarId_2148_, v___y_2150_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1___boxed(lean_object* v_mvarId_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_){
_start:
{
lean_object* v_res_2162_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1(v_mvarId_2156_, v___y_2157_, v___y_2158_, v___y_2159_, v___y_2160_);
v_res_2162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2162_, 0, _res.v0);
}
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v___y_2158_);
lean_dec_ref(v___y_2157_);
lean_dec(v_mvarId_2156_);
return v_res_2162_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6(lean_object* v_00_u03b1_2163_, lean_object* v_msg_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___redArg(v_msg_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6___boxed(lean_object* v_00_u03b1_2172_, lean_object* v_msg_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_){
_start:
{
lean_object* v_res_2179_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_rwMatcher_spec__6(v_00_u03b1_2172_, v_msg_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_);
v_res_2179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2179_, 0, _res.v0);
}
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec_ref(v___y_2174_);
return v_res_2179_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15(lean_object* v_00_u03b1_2180_, lean_object* v_x_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___redArg(v_x_2181_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15___boxed(lean_object* v_00_u03b1_2189_, lean_object* v_x_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
lean_object* v_res_2196_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_rwMatcher_spec__12_spec__15(v_00_u03b1_2189_, v_x_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_);
v_res_2196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2196_, 0, _res.v0);
}
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec_ref(v_x_2190_);
return v_res_2196_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1(lean_object* v_00_u03b2_2197_, lean_object* v_x_2198_, lean_object* v_x_2199_){
_start:
{
uint8_t v___x_2200_; 
v___x_2200_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___redArg(v_x_2198_, v_x_2199_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2201_, lean_object* v_x_2202_, lean_object* v_x_2203_){
_start:
{
uint8_t v_res_2204_; lean_object* v_r_2205_; 
v_res_2204_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1(v_00_u03b2_2201_, v_x_2202_, v_x_2203_);
lean_dec(v_x_2203_);
lean_dec_ref(v_x_2202_);
v_r_2205_ = lean_box(v_res_2204_);
return v_r_2205_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6(lean_object* v_00_u03b2_2206_, lean_object* v_x_2207_, size_t v_x_2208_, lean_object* v_x_2209_){
_start:
{
uint8_t v___x_2210_; 
v___x_2210_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___redArg(v_x_2207_, v_x_2208_, v_x_2209_);
return v___x_2210_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6___boxed(lean_object* v_00_u03b2_2211_, lean_object* v_x_2212_, lean_object* v_x_2213_, lean_object* v_x_2214_){
_start:
{
size_t v_x_88595__boxed_2215_; uint8_t v_res_2216_; lean_object* v_r_2217_; 
v_x_88595__boxed_2215_ = lean_unbox_usize(v_x_2213_);
lean_dec(v_x_2213_);
v_res_2216_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6(v_00_u03b2_2211_, v_x_2212_, v_x_88595__boxed_2215_, v_x_2214_);
lean_dec(v_x_2214_);
lean_dec_ref(v_x_2212_);
v_r_2217_ = lean_box(v_res_2216_);
return v_r_2217_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18(lean_object* v_00_u03b2_2218_, lean_object* v_keys_2219_, lean_object* v_vals_2220_, lean_object* v_heq_2221_, lean_object* v_k_2222_, uint8_t v_miss_2223_, size_t v_i_2224_){
_start:
{
uint8_t v___x_2225_; 
v___x_2225_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___redArg(v_keys_2219_, v_k_2222_, v_miss_2223_, v_i_2224_);
return v___x_2225_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18___boxed(lean_object* v_00_u03b2_2226_, lean_object* v_keys_2227_, lean_object* v_vals_2228_, lean_object* v_heq_2229_, lean_object* v_k_2230_, lean_object* v_miss_2231_, lean_object* v_i_2232_){
_start:
{
uint8_t v_miss_boxed_2233_; size_t v_i_boxed_2234_; uint8_t v_res_2235_; lean_object* v_r_2236_; 
v_miss_boxed_2233_ = lean_unbox(v_miss_2231_);
v_i_boxed_2234_ = lean_unbox_usize(v_i_2232_);
lean_dec(v_i_2232_);
v_res_2235_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_rwMatcher_spec__1_spec__1_spec__6_spec__18(v_00_u03b2_2226_, v_keys_2227_, v_vals_2228_, v_heq_2229_, v_k_2230_, v_miss_boxed_2233_, v_i_boxed_2234_);
lean_dec(v_k_2230_);
lean_dec_ref(v_vals_2228_);
lean_dec_ref(v_keys_2227_);
v_r_2236_ = lean_box(v_res_2235_);
return v_r_2236_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Refl(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_Rewrite(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Refl(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_Rewrite(builtin);
}
#ifdef __cplusplus
}
#endif
