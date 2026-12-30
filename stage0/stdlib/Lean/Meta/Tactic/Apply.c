// Lean compiler output
// Module: Lean.Meta.Tactic.Apply
// Imports: public import Lean.Meta.Tactic.Util public import Lean.PrettyPrinter import Lean.Meta.AppBuilder import Init.Omega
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_MVarId_headBetaType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_BinderInfo_isInstImplicit(uint8_t);
lean_object* l_Lean_Meta_appendTag(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_setTag___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getMVarsNoDelayed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FindMVar_main(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkUnfoldAxiomsNote(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLazyM(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescopeReducing(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaBoundedTelescope(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_get___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgsAux___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgsAux___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_getExpectedNumArgsAux___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_getExpectedNumArgsAux___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_getExpectedNumArgsAux___closed__0 = (const lean_object*)&l_Lean_Meta_getExpectedNumArgsAux___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgsAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgsAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\nwith the goal"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "could not unify the "};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "the term"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "conclusion"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__10_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " is"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "The full type of "};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "apply"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(171, 239, 198, 100, 229, 128, 136, 1)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "failed to assign synthesized instance"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__1_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__2_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__1_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_synthAppInstances(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_synthAppInstances___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_appendParentTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendParentTag___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_postprocessAppMVars(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_postprocessAppMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals_spec__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_MVarId_apply_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_apply_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_MVarId_apply_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_MVarId_apply_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_apply___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_apply___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_apply___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_applyConst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lean_MVarId_applyConst___closed__0 = (const lean_object*)&l_Lean_MVarId_applyConst___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_applyConst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyConst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Type mismatch: target is"};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__1;
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "\nbut applied expression has type"};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__3;
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "\nafter applying "};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__4_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__5;
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " arguments."};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__6 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__6_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__7;
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Applied type takes fewer than "};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__8 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__8_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__9;
static const lean_string_object l_Lean_MVarId_applyN___lam__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " arguments:\n"};
static const lean_object* l_Lean_MVarId_applyN___lam__0___closed__10 = (const lean_object*)&l_Lean_MVarId_applyN___lam__0___closed__10_value;
static lean_once_cell_t l_Lean_MVarId_applyN___lam__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_applyN___lam__0___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyN___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyN___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyN(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyN___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(58, 46, 244, 208, 18, 71, 77, 162)}};
static const lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAndCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAndCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_splitAndCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "splitAnd"};
static const lean_object* l_Lean_MVarId_splitAndCore___closed__0 = (const lean_object*)&l_Lean_MVarId_splitAndCore___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_splitAndCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_splitAndCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 13, 24, 72, 20, 48, 2, 32)}};
static const lean_object* l_Lean_MVarId_splitAndCore___closed__1 = (const lean_object*)&l_Lean_MVarId_splitAndCore___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAndCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAndCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAnd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAnd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_exfalso___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_MVarId_exfalso___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_exfalso___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_Lean_MVarId_exfalso___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_exfalso___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_exfalso___lam__0___closed__2;
static const lean_string_object l_Lean_MVarId_exfalso___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l_Lean_MVarId_exfalso___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_exfalso___lam__0___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l_Lean_MVarId_exfalso___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__4_value_aux_0),((lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(51, 114, 54, 50, 40, 156, 62, 47)}};
static const lean_object* l_Lean_MVarId_exfalso___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_exfalso___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_exfalso___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_exfalso___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "exfalso"};
static const lean_object* l_Lean_MVarId_exfalso___closed__0 = (const lean_object*)&l_Lean_MVarId_exfalso___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_exfalso___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_exfalso___closed__0_value),LEAN_SCALAR_PTR_LITERAL(214, 71, 194, 225, 45, 41, 69, 140)}};
static const lean_object* l_Lean_MVarId_exfalso___closed__1 = (const lean_object*)&l_Lean_MVarId_exfalso___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_exfalso___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_nthConstructor___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "target is not an inductive datatype"};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_nthConstructor___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__0_value)}};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_nthConstructor___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__1_value)}};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_nthConstructor___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__2_value)}};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__3_value;
static const lean_string_object l_Lean_MVarId_nthConstructor___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "index "};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__4_value;
static const lean_string_object l_Lean_MVarId_nthConstructor___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = " out of bounds, only "};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__5 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__5_value;
static const lean_string_object l_Lean_MVarId_nthConstructor___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " constructors"};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__6 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__6_value;
static const lean_string_object l_Lean_MVarId_nthConstructor___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = " tactic works for inductive types with exactly "};
static const lean_object* l_Lean_MVarId_nthConstructor___lam__0___closed__7 = (const lean_object*)&l_Lean_MVarId_nthConstructor___lam__0___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_nthConstructor___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_nthConstructor___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_nthConstructor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_nthConstructor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_iffOfEq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_MVarId_iffOfEq___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_iffOfEq___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_iffOfEq___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_iffOfEq___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_iffOfEq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_iffOfEq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_iffOfEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "iff_of_eq"};
static const lean_object* l_Lean_MVarId_iffOfEq___closed__0 = (const lean_object*)&l_Lean_MVarId_iffOfEq___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_iffOfEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_iffOfEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(186, 65, 13, 14, 191, 127, 32, 251)}};
static const lean_object* l_Lean_MVarId_iffOfEq___closed__1 = (const lean_object*)&l_Lean_MVarId_iffOfEq___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_iffOfEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_iffOfEq___closed__2;
static const lean_ctor_object l_Lean_MVarId_iffOfEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_MVarId_iffOfEq___closed__3 = (const lean_object*)&l_Lean_MVarId_iffOfEq___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_iffOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_iffOfEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_propext___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "propext"};
static const lean_object* l_Lean_MVarId_propext___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_propext___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_propext___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_propext___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(53, 150, 49, 30, 125, 3, 39, 172)}};
static const lean_object* l_Lean_MVarId_propext___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_propext___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_MVarId_propext___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_propext___lam__0___closed__2;
static const lean_string_object l_Lean_MVarId_propext___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_MVarId_propext___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_propext___lam__0___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_propext___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_propext___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_MVarId_propext___lam__0___closed__4 = (const lean_object*)&l_Lean_MVarId_propext___lam__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_propext___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_propext___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_propext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_propext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_proofIrrelHeq___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_proofIrrelHeq___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__1_value;
static const lean_string_object l_Lean_MVarId_proofIrrelHeq___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "proof_irrel_heq"};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_proofIrrelHeq___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(180, 105, 248, 247, 187, 48, 190, 226)}};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_proofIrrelHeq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proofIrrelHeq"};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___closed__0 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_proofIrrelHeq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_proofIrrelHeq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 31, 69, 85, 58, 186, 233, 113)}};
static const lean_object* l_Lean_MVarId_proofIrrelHeq___closed__1 = (const lean_object*)&l_Lean_MVarId_proofIrrelHeq___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_subsingletonElim___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Subsingleton"};
static const lean_object* l_Lean_MVarId_subsingletonElim___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_subsingletonElim___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_subsingletonElim___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_subsingletonElim___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 130, 42, 228, 248, 162, 23, 186)}};
static const lean_ctor_object l_Lean_MVarId_subsingletonElim___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_subsingletonElim___lam__0___closed__1_value_aux_0),((lean_object*)&l_Lean_MVarId_exfalso___lam__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(79, 85, 152, 16, 239, 41, 62, 212)}};
static const lean_object* l_Lean_MVarId_subsingletonElim___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_subsingletonElim___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_subsingletonElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_subsingletonElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_subsingletonElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "subsingletonElim"};
static const lean_object* l_Lean_MVarId_subsingletonElim___closed__0 = (const lean_object*)&l_Lean_MVarId_subsingletonElim___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_subsingletonElim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_subsingletonElim___closed__0_value),LEAN_SCALAR_PTR_LITERAL(73, 225, 81, 216, 132, 143, 62, 229)}};
static const lean_object* l_Lean_MVarId_subsingletonElim___closed__1 = (const lean_object*)&l_Lean_MVarId_subsingletonElim___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_subsingletonElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_subsingletonElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0(lean_object* v_k_1_, lean_object* v_b_2_, lean_object* v_c_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_){
_start:
{
lean_object* v___x_9_; 
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_5_);
lean_inc_ref(v___y_4_);
v___x_9_ = lean_apply_7(v_k_1_, v_b_2_, v_c_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_9_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_9_);
lean_dec_ref(v___x_9_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0___boxed(lean_object* v_k_10_, lean_object* v_b_11_, lean_object* v_c_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0(v_k_10_, v_b_11_, v_c_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec(v___y_16_);
lean_dec_ref(v___y_15_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(lean_object* v_type_19_, lean_object* v_k_20_, uint8_t v_cleanupAnnotations_21_, uint8_t v_whnfType_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_){
_start:
{
lean_object* v___f_28_; lean_object* v___y_29_; uint8_t v___y_30_; 
v___f_28_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_28_, 0, v_k_20_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_19_, v___f_28_, v_cleanupAnnotations_21_, v_whnfType_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v___y_29_ = _res.v0;
v___y_30_ = _res.v1;
}
if (v___y_30_ == 0)
{
uint8_t v_tag_31_; 
v_tag_31_ = 0;
struct lean_results_1 _res = {v___y_29_, v_tag_31_};
return _res;
}
else
{
uint8_t v_tag_32_; 
v_tag_32_ = 1;
struct lean_results_1 _res = {v___y_29_, v_tag_32_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg___boxed(lean_object* v_type_33_, lean_object* v_k_34_, lean_object* v_cleanupAnnotations_35_, lean_object* v_whnfType_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_42_; uint8_t v_whnfType_boxed_43_; lean_object* v_res_44_; 
v_cleanupAnnotations_boxed_42_ = lean_unbox(v_cleanupAnnotations_35_);
v_whnfType_boxed_43_ = lean_unbox(v_whnfType_36_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(v_type_33_, v_k_34_, v_cleanupAnnotations_boxed_42_, v_whnfType_boxed_43_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_44_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_44_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
return v_res_44_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0(lean_object* v_00_u03b1_45_, lean_object* v_type_46_, lean_object* v_k_47_, uint8_t v_cleanupAnnotations_48_, uint8_t v_whnfType_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(v_type_46_, v_k_47_, v_cleanupAnnotations_48_, v_whnfType_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___boxed(lean_object* v_00_u03b1_57_, lean_object* v_type_58_, lean_object* v_k_59_, lean_object* v_cleanupAnnotations_60_, lean_object* v_whnfType_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_67_; uint8_t v_whnfType_boxed_68_; lean_object* v_res_69_; 
v_cleanupAnnotations_boxed_67_ = lean_unbox(v_cleanupAnnotations_60_);
v_whnfType_boxed_68_ = lean_unbox(v_whnfType_61_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0(v_00_u03b1_57_, v_type_58_, v_k_59_, v_cleanupAnnotations_boxed_67_, v_whnfType_boxed_68_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgsAux___lam__0(lean_object* v_xs_70_, lean_object* v_body_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; uint8_t v_tag_82_; 
v___x_77_ = lean_array_get_size(v_xs_70_);
v___x_78_ = l_Lean_Expr_getAppFn(v_body_71_);
v___x_79_ = l_Lean_Expr_isMVar(v___x_78_);
lean_dec_ref(v___x_78_);
v___x_80_ = lean_box(v___x_79_);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_77_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgsAux___lam__0___boxed(lean_object* v_xs_83_, lean_object* v_body_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgsAux___lam__0(v_xs_83_, v_body_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
lean_dec_ref(v_body_84_);
lean_dec_ref(v_xs_83_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgsAux(lean_object* v_e_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
lean_object* v___y_99_; lean_object* v___x_104_; uint8_t v_transparency_105_; lean_object* v___f_106_; uint8_t v___x_107_; uint8_t v___x_108_; uint8_t v___x_109_; 
v___x_104_ = l_Lean_Meta_Context_config(v_a_93_);
v_transparency_105_ = lean_ctor_get_uint8(v___x_104_, 9);
lean_dec_ref(v___x_104_);
v___f_106_ = ((lean_object*)(l_Lean_Meta_getExpectedNumArgsAux___closed__0));
v___x_107_ = 0;
v___x_108_ = 1;
v___x_109_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_105_, v___x_108_);
if (v___x_109_ == 0)
{
lean_object* v_keyedConfig_110_; uint8_t v_trackZetaDelta_111_; lean_object* v_zetaDeltaSet_112_; lean_object* v_lctx_113_; lean_object* v_localInstances_114_; lean_object* v_defEqCtx_x3f_115_; lean_object* v_synthPendingDepth_116_; lean_object* v_customCanUnfoldPredicate_x3f_117_; uint8_t v_univApprox_118_; uint8_t v_inTypeClassResolution_119_; uint8_t v_cacheInferType_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v_keyedConfig_110_ = lean_ctor_get(v_a_93_, 0);
v_trackZetaDelta_111_ = lean_ctor_get_uint8(v_a_93_, sizeof(void*)*7);
v_zetaDeltaSet_112_ = lean_ctor_get(v_a_93_, 1);
v_lctx_113_ = lean_ctor_get(v_a_93_, 2);
v_localInstances_114_ = lean_ctor_get(v_a_93_, 3);
v_defEqCtx_x3f_115_ = lean_ctor_get(v_a_93_, 4);
v_synthPendingDepth_116_ = lean_ctor_get(v_a_93_, 5);
v_customCanUnfoldPredicate_x3f_117_ = lean_ctor_get(v_a_93_, 6);
v_univApprox_118_ = lean_ctor_get_uint8(v_a_93_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_119_ = lean_ctor_get_uint8(v_a_93_, sizeof(void*)*7 + 2);
v_cacheInferType_120_ = lean_ctor_get_uint8(v_a_93_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_110_);
v___x_121_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_108_, v_keyedConfig_110_);
lean_inc(v_customCanUnfoldPredicate_x3f_117_);
lean_inc(v_synthPendingDepth_116_);
lean_inc(v_defEqCtx_x3f_115_);
lean_inc_ref(v_localInstances_114_);
lean_inc_ref(v_lctx_113_);
lean_inc(v_zetaDeltaSet_112_);
v___x_122_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_122_, 0, v___x_121_);
lean_ctor_set(v___x_122_, 1, v_zetaDeltaSet_112_);
lean_ctor_set(v___x_122_, 2, v_lctx_113_);
lean_ctor_set(v___x_122_, 3, v_localInstances_114_);
lean_ctor_set(v___x_122_, 4, v_defEqCtx_x3f_115_);
lean_ctor_set(v___x_122_, 5, v_synthPendingDepth_116_);
lean_ctor_set(v___x_122_, 6, v_customCanUnfoldPredicate_x3f_117_);
lean_ctor_set_uint8(v___x_122_, sizeof(void*)*7, v_trackZetaDelta_111_);
lean_ctor_set_uint8(v___x_122_, sizeof(void*)*7 + 1, v_univApprox_118_);
lean_ctor_set_uint8(v___x_122_, sizeof(void*)*7 + 2, v_inTypeClassResolution_119_);
lean_ctor_set_uint8(v___x_122_, sizeof(void*)*7 + 3, v_cacheInferType_120_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(v_e_92_, v___f_106_, v___x_107_, v___x_107_, v___x_122_, v_a_94_, v_a_95_, v_a_96_);
v___x_123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_123_, 0, _res.v0);
}
lean_dec_ref_known(v___x_122_, 7);
v___y_99_ = v___x_123_;
goto v___jp_98_;
}
else
{
lean_object* v___x_124_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_getExpectedNumArgsAux_spec__0___redArg(v_e_92_, v___f_106_, v___x_107_, v___x_107_, v_a_93_, v_a_94_, v_a_95_, v_a_96_);
v___x_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_124_, 0, _res.v0);
}
v___y_99_ = v___x_124_;
goto v___jp_98_;
}
v___jp_98_:
{
if (lean_ptr_tag(v___y_99_) == 0)
{
lean_object* v_a_100_; uint8_t v_tag_101_; 
v_a_100_ = lean_ctor_get(v___y_99_, 0);
lean_inc(v_a_100_);
lean_dec_ref_known(v___y_99_, 1);
v_tag_101_ = 0;
struct lean_results_1 _res = {v_a_100_, v_tag_101_};
return _res;
}
else
{
lean_object* v_a_102_; uint8_t v_tag_103_; 
v_a_102_ = lean_ctor_get(v___y_99_, 0);
lean_inc(v_a_102_);
lean_dec_ref_known(v___y_99_, 1);
v_tag_103_ = 1;
struct lean_results_1 _res = {v_a_102_, v_tag_103_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgsAux___boxed(lean_object* v_e_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgsAux(v_e_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
lean_dec(v_a_127_);
lean_dec_ref(v_a_126_);
return v_res_131_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getExpectedNumArgs(lean_object* v_e_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v___y_138_; uint8_t v___y_139_; 
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgsAux(v_e_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
v___y_138_ = _res.v0;
v___y_139_ = _res.v1;
}
if (v___y_139_ == 0)
{
lean_object* v_fst_140_; uint8_t v_tag_141_; 
v_fst_140_ = lean_ctor_get(v___y_138_, 0);
lean_inc(v_fst_140_);
lean_dec(v___y_138_);
v_tag_141_ = 0;
struct lean_results_1 _res = {v_fst_140_, v_tag_141_};
return _res;
}
else
{
uint8_t v_tag_142_; 
v_tag_142_ = 1;
struct lean_results_1 _res = {v___y_138_, v_tag_142_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getExpectedNumArgs___boxed(lean_object* v_e_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgs(v_e_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
return v_res_149_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
v___x_151_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__0));
v___x_152_ = l_Lean_stringToMessageData(v___x_151_);
return v___x_152_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__2));
v___x_155_ = l_Lean_stringToMessageData(v___x_154_);
return v___x_155_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__4));
v___x_158_ = l_Lean_stringToMessageData(v___x_157_);
return v___x_158_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0(lean_object* v_config_166_, lean_object* v___y_167_, lean_object* v_targetType_168_, lean_object* v___y_169_, lean_object* v_term_x3f_170_, lean_object* v_conclusionType_x3f_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
uint8_t v_trackZetaDelta_177_; lean_object* v_zetaDeltaSet_178_; lean_object* v_lctx_179_; lean_object* v_localInstances_180_; lean_object* v_defEqCtx_x3f_181_; lean_object* v_synthPendingDepth_182_; lean_object* v_customCanUnfoldPredicate_x3f_183_; uint8_t v_univApprox_184_; uint8_t v_inTypeClassResolution_185_; uint8_t v_cacheInferType_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_233_; 
v_trackZetaDelta_177_ = lean_ctor_get_uint8(v___y_172_, sizeof(void*)*7);
v_zetaDeltaSet_178_ = lean_ctor_get(v___y_172_, 1);
v_lctx_179_ = lean_ctor_get(v___y_172_, 2);
v_localInstances_180_ = lean_ctor_get(v___y_172_, 3);
v_defEqCtx_x3f_181_ = lean_ctor_get(v___y_172_, 4);
v_synthPendingDepth_182_ = lean_ctor_get(v___y_172_, 5);
v_customCanUnfoldPredicate_x3f_183_ = lean_ctor_get(v___y_172_, 6);
v_univApprox_184_ = lean_ctor_get_uint8(v___y_172_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_185_ = lean_ctor_get_uint8(v___y_172_, sizeof(void*)*7 + 2);
v_cacheInferType_186_ = lean_ctor_get_uint8(v___y_172_, sizeof(void*)*7 + 3);
v_isSharedCheck_233_ = !lean_is_exclusive(v___y_172_);
if (v_isSharedCheck_233_ == 0)
{
lean_object* v_unused_234_; 
v_unused_234_ = lean_ctor_get(v___y_172_, 0);
lean_dec(v_unused_234_);
v___x_188_ = v___y_172_;
v_isShared_189_ = v_isSharedCheck_233_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_183_);
lean_inc(v_synthPendingDepth_182_);
lean_inc(v_defEqCtx_x3f_181_);
lean_inc(v_localInstances_180_);
lean_inc(v_lctx_179_);
lean_inc(v_zetaDeltaSet_178_);
lean_dec(v___y_172_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_233_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
uint64_t v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_190_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v_config_166_);
v___x_191_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_191_, 0, v_config_166_);
lean_ctor_set_uint64(v___x_191_, sizeof(void*)*1, v___x_190_);
if (v_isShared_189_ == 0)
{
lean_ctor_set(v___x_188_, 0, v___x_191_);
v___x_193_ = v___x_188_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_zetaDeltaSet_178_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v_lctx_179_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_localInstances_180_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_defEqCtx_x3f_181_);
lean_ctor_set(v_reuseFailAlloc_232_, 5, v_synthPendingDepth_182_);
lean_ctor_set(v_reuseFailAlloc_232_, 6, v_customCanUnfoldPredicate_x3f_183_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*7, v_trackZetaDelta_177_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*7 + 1, v_univApprox_184_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*7 + 2, v_inTypeClassResolution_185_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*7 + 3, v_cacheInferType_186_);
v___x_193_ = v_reuseFailAlloc_232_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___y_194_; uint8_t v___y_195_; 
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v___y_167_, v_targetType_168_, v___x_193_, v___y_173_, v___y_174_, v___y_175_);
v___y_194_ = _res.v0;
v___y_195_ = _res.v1;
}
if (v___y_195_ == 0)
{
lean_object* v_fst_196_; lean_object* v_snd_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_230_; 
v_fst_196_ = lean_ctor_get(v___y_194_, 0);
v_snd_197_ = lean_ctor_get(v___y_194_, 1);
v_isSharedCheck_230_ = !lean_is_exclusive(v___y_194_);
if (v_isSharedCheck_230_ == 0)
{
v___x_199_ = v___y_194_;
v_isShared_200_ = v_isSharedCheck_230_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_snd_197_);
lean_inc(v_fst_196_);
lean_dec(v___y_194_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_230_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v___y_218_; 
if (!lean_is_scalar(v_conclusionType_x3f_171_))
{
lean_object* v___x_229_; 
v___x_229_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__10));
v___y_218_ = v___x_229_;
goto v___jp_217_;
}
else
{
lean_object* v___x_228_; 
v___x_228_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__9));
v___y_218_ = v___x_228_;
goto v___jp_217_;
}
v___jp_201_:
{
lean_object* v___x_206_; 
if (v_isShared_200_ == 0)
{
lean_ctor_set_tag(v___x_199_, 8);
lean_ctor_set(v___x_199_, 1, v___y_204_);
lean_ctor_set(v___x_199_, 0, v___y_203_);
v___x_206_ = v___x_199_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_216_; 
v_reuseFailAlloc_216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_216_, 0, v___y_203_);
lean_ctor_set(v_reuseFailAlloc_216_, 1, v___y_204_);
v___x_206_ = v_reuseFailAlloc_216_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v_tag_215_; 
v___x_207_ = l_Lean_indentExpr(v_fst_196_);
v___x_208_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_208_, 0, v___x_206_);
lean_ctor_set(v___x_208_, 1, v___x_207_);
v___x_209_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__1);
v___x_210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_210_, 0, v___x_208_);
lean_ctor_set(v___x_210_, 1, v___x_209_);
v___x_211_ = l_Lean_indentExpr(v_snd_197_);
v___x_212_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_212_, 0, v___x_210_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
v___x_213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v___y_169_);
v___x_214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v___y_202_);
v_tag_215_ = 0;
struct lean_results_1 _res = {v___x_214_, v_tag_215_};
return _res;
}
}
v___jp_217_:
{
lean_object* v___y_219_; uint8_t v___y_220_; 
lean_inc(v_snd_197_);
lean_inc(v_fst_196_);
{
struct lean_results_1 _res = l_Lean_Meta_mkUnfoldAxiomsNote(v_fst_196_, v_snd_197_, v___x_193_, v___y_173_, v___y_174_, v___y_175_);
v___y_219_ = _res.v0;
v___y_220_ = _res.v1;
}
lean_dec_ref(v___x_193_);
if (v___y_220_ == 0)
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_221_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__3);
lean_inc_ref(v___y_218_);
v___x_222_ = l_Lean_stringToMessageData(v___y_218_);
v___x_223_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_223_, 0, v___x_221_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__5);
v___x_225_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_225_, 0, v___x_223_);
lean_ctor_set(v___x_225_, 1, v___x_224_);
if (!lean_is_scalar(v_term_x3f_170_))
{
lean_object* v_val_227_; 
v_val_227_ = lean_ctor_get(v_term_x3f_170_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v_term_x3f_170_, 1);
v___y_202_ = v___y_219_;
v___y_203_ = v___x_225_;
v___y_204_ = v_val_227_;
goto v___jp_201_;
}
else
{
lean_object* v___x_226_; 
v___x_226_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__8));
v___y_202_ = v___y_219_;
v___y_203_ = v___x_225_;
v___y_204_ = v___x_226_;
goto v___jp_201_;
}
}
else
{
lean_del_object(v___x_199_);
lean_dec(v_snd_197_);
lean_dec(v_fst_196_);
lean_dec(v_term_x3f_170_);
lean_dec_ref(v___y_169_);
struct lean_results_1 _res = {v___y_219_, v___y_220_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_231_; 
lean_dec_ref(v___x_193_);
lean_dec(v_term_x3f_170_);
lean_dec_ref(v___y_169_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_194_, v_tag_231_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___boxed(lean_object* v_config_235_, lean_object* v___y_236_, lean_object* v_targetType_237_, lean_object* v___y_238_, lean_object* v_term_x3f_239_, lean_object* v_conclusionType_x3f_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
lean_object* v_res_246_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0(v_config_235_, v___y_236_, v_targetType_237_, v___y_238_, v_term_x3f_239_, v_conclusionType_x3f_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v_res_246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_246_, 0, _res.v0);
}
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec(v_conclusionType_x3f_240_);
return v_res_246_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1(void){
_start:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__0));
v___x_249_ = l_Lean_stringToMessageData(v___x_248_);
return v___x_249_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__2));
v___x_252_ = l_Lean_stringToMessageData(v___x_251_);
return v___x_252_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5(void){
_start:
{
lean_object* v___x_254_; lean_object* v___x_255_; 
v___x_254_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__4));
v___x_255_ = l_Lean_stringToMessageData(v___x_254_);
return v___x_255_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg(lean_object* v_mvarId_259_, lean_object* v_eType_260_, lean_object* v_conclusionType_x3f_261_, lean_object* v_targetType_262_, lean_object* v_term_x3f_263_, uint8_t v_approx_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_){
_start:
{
lean_object* v___y_271_; lean_object* v___y_272_; lean_object* v___y_273_; lean_object* v___y_274_; lean_object* v___y_275_; lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___y_278_; lean_object* v___y_279_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_292_; lean_object* v___y_293_; lean_object* v___y_294_; lean_object* v___y_295_; lean_object* v___y_296_; lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v___y_299_; lean_object* v___y_307_; lean_object* v___y_308_; lean_object* v___y_309_; lean_object* v___y_310_; lean_object* v___y_311_; lean_object* v___y_312_; lean_object* v___y_313_; lean_object* v___y_314_; lean_object* v_config_320_; lean_object* v___y_321_; lean_object* v___y_322_; lean_object* v___y_323_; lean_object* v___y_324_; 
if (v_approx_264_ == 0)
{
lean_object* v___x_328_; 
v___x_328_ = l_Lean_Meta_Context_config(v_a_265_);
v_config_320_ = v___x_328_;
v___y_321_ = v_a_265_;
v___y_322_ = v_a_266_;
v___y_323_ = v_a_267_;
v___y_324_ = v_a_268_;
goto v___jp_319_;
}
else
{
lean_object* v___x_329_; uint8_t v_constApprox_330_; uint8_t v_isDefEqStuckEx_331_; uint8_t v_unificationHints_332_; uint8_t v_proofIrrelevance_333_; uint8_t v_assignSyntheticOpaque_334_; uint8_t v_offsetCnstrs_335_; uint8_t v_transparency_336_; uint8_t v_etaStruct_337_; uint8_t v_univApprox_338_; uint8_t v_iota_339_; uint8_t v_beta_340_; uint8_t v_proj_341_; uint8_t v_zeta_342_; uint8_t v_zetaDelta_343_; uint8_t v_zetaUnused_344_; uint8_t v_zetaHave_345_; uint8_t v_canUnfoldPredicateConfig_346_; uint8_t v_stringLitToCtor_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_368_; 
v___x_329_ = l_Lean_Meta_Context_config(v_a_265_);
v_constApprox_330_ = lean_ctor_get_uint8(v___x_329_, 3);
v_isDefEqStuckEx_331_ = lean_ctor_get_uint8(v___x_329_, 4);
v_unificationHints_332_ = lean_ctor_get_uint8(v___x_329_, 5);
v_proofIrrelevance_333_ = lean_ctor_get_uint8(v___x_329_, 6);
v_assignSyntheticOpaque_334_ = lean_ctor_get_uint8(v___x_329_, 7);
v_offsetCnstrs_335_ = lean_ctor_get_uint8(v___x_329_, 8);
v_transparency_336_ = lean_ctor_get_uint8(v___x_329_, 9);
v_etaStruct_337_ = lean_ctor_get_uint8(v___x_329_, 10);
v_univApprox_338_ = lean_ctor_get_uint8(v___x_329_, 11);
v_iota_339_ = lean_ctor_get_uint8(v___x_329_, 12);
v_beta_340_ = lean_ctor_get_uint8(v___x_329_, 13);
v_proj_341_ = lean_ctor_get_uint8(v___x_329_, 14);
v_zeta_342_ = lean_ctor_get_uint8(v___x_329_, 15);
v_zetaDelta_343_ = lean_ctor_get_uint8(v___x_329_, 16);
v_zetaUnused_344_ = lean_ctor_get_uint8(v___x_329_, 17);
v_zetaHave_345_ = lean_ctor_get_uint8(v___x_329_, 18);
v_canUnfoldPredicateConfig_346_ = lean_ctor_get_uint8(v___x_329_, 19);
v_stringLitToCtor_347_ = lean_ctor_get_uint8(v___x_329_, 20);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_368_ == 0)
{
v___x_349_ = v___x_329_;
v_isShared_350_ = v_isSharedCheck_368_;
goto v_resetjp_348_;
}
else
{
lean_dec(v___x_329_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_368_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_352_; 
if (v_isShared_350_ == 0)
{
v___x_352_ = v___x_349_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 3, v_constApprox_330_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 4, v_isDefEqStuckEx_331_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 5, v_unificationHints_332_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 6, v_proofIrrelevance_333_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 7, v_assignSyntheticOpaque_334_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 8, v_offsetCnstrs_335_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 9, v_transparency_336_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 10, v_etaStruct_337_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 11, v_univApprox_338_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 12, v_iota_339_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 13, v_beta_340_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 14, v_proj_341_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 15, v_zeta_342_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 16, v_zetaDelta_343_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 17, v_zetaUnused_344_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 18, v_zetaHave_345_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 19, v_canUnfoldPredicateConfig_346_);
lean_ctor_set_uint8(v_reuseFailAlloc_367_, 20, v_stringLitToCtor_347_);
v___x_352_ = v_reuseFailAlloc_367_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
uint8_t v_trackZetaDelta_353_; lean_object* v_zetaDeltaSet_354_; lean_object* v_lctx_355_; lean_object* v_localInstances_356_; lean_object* v_defEqCtx_x3f_357_; lean_object* v_synthPendingDepth_358_; lean_object* v_customCanUnfoldPredicate_x3f_359_; uint8_t v_univApprox_360_; uint8_t v_inTypeClassResolution_361_; uint8_t v_cacheInferType_362_; uint64_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
lean_ctor_set_uint8(v___x_352_, 0, v_approx_264_);
lean_ctor_set_uint8(v___x_352_, 1, v_approx_264_);
lean_ctor_set_uint8(v___x_352_, 2, v_approx_264_);
v_trackZetaDelta_353_ = lean_ctor_get_uint8(v_a_265_, sizeof(void*)*7);
v_zetaDeltaSet_354_ = lean_ctor_get(v_a_265_, 1);
v_lctx_355_ = lean_ctor_get(v_a_265_, 2);
v_localInstances_356_ = lean_ctor_get(v_a_265_, 3);
v_defEqCtx_x3f_357_ = lean_ctor_get(v_a_265_, 4);
v_synthPendingDepth_358_ = lean_ctor_get(v_a_265_, 5);
v_customCanUnfoldPredicate_x3f_359_ = lean_ctor_get(v_a_265_, 6);
v_univApprox_360_ = lean_ctor_get_uint8(v_a_265_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_361_ = lean_ctor_get_uint8(v_a_265_, sizeof(void*)*7 + 2);
v_cacheInferType_362_ = lean_ctor_get_uint8(v_a_265_, sizeof(void*)*7 + 3);
v___x_363_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_352_);
v___x_364_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_364_, 0, v___x_352_);
lean_ctor_set_uint64(v___x_364_, sizeof(void*)*1, v___x_363_);
lean_inc(v_customCanUnfoldPredicate_x3f_359_);
lean_inc(v_synthPendingDepth_358_);
lean_inc(v_defEqCtx_x3f_357_);
lean_inc_ref(v_localInstances_356_);
lean_inc_ref(v_lctx_355_);
lean_inc(v_zetaDeltaSet_354_);
v___x_365_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_365_, 0, v___x_364_);
lean_ctor_set(v___x_365_, 1, v_zetaDeltaSet_354_);
lean_ctor_set(v___x_365_, 2, v_lctx_355_);
lean_ctor_set(v___x_365_, 3, v_localInstances_356_);
lean_ctor_set(v___x_365_, 4, v_defEqCtx_x3f_357_);
lean_ctor_set(v___x_365_, 5, v_synthPendingDepth_358_);
lean_ctor_set(v___x_365_, 6, v_customCanUnfoldPredicate_x3f_359_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*7, v_trackZetaDelta_353_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*7 + 1, v_univApprox_360_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*7 + 2, v_inTypeClassResolution_361_);
lean_ctor_set_uint8(v___x_365_, sizeof(void*)*7 + 3, v_cacheInferType_362_);
v___x_366_ = l_Lean_Meta_Context_config(v___x_365_);
lean_dec_ref_known(v___x_365_, 7);
v_config_320_ = v___x_366_;
v___y_321_ = v_a_265_;
v___y_322_ = v_a_266_;
v___y_323_ = v_a_267_;
v___y_324_ = v_a_268_;
goto v___jp_319_;
}
}
}
v___jp_270_:
{
lean_object* v___f_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___y_287_; uint8_t v___y_288_; 
lean_inc_ref(v_targetType_262_);
v___f_280_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_280_, 0, v___y_271_);
lean_closure_set(v___f_280_, 1, v___y_272_);
lean_closure_set(v___f_280_, 2, v_targetType_262_);
lean_closure_set(v___f_280_, 3, v___y_279_);
lean_closure_set(v___f_280_, 4, v_term_x3f_263_);
lean_closure_set(v___f_280_, 5, v_conclusionType_x3f_261_);
v___x_281_ = lean_unsigned_to_nat(2u);
v___x_282_ = lean_mk_empty_array_with_capacity(v___x_281_);
v___x_283_ = lean_array_push(v___x_282_, v_eType_260_);
v___x_284_ = lean_array_push(v___x_283_, v_targetType_262_);
v___x_285_ = l_Lean_MessageData_ofLazyM(v___f_280_, v___x_284_);
v___x_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
lean_inc(v___y_278_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v___y_278_, v___y_273_, v___x_286_, v___y_275_, v___y_277_, v___y_274_, v___y_276_);
v___y_287_ = _res.v0;
v___y_288_ = _res.v1;
}
lean_dec_ref_known(v___x_286_, 1);
struct lean_results_1 _res = {v___y_287_, v___y_288_};
return _res;
}
v___jp_289_:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
lean_inc_ref(v___y_298_);
v___x_300_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_300_, 0, v___y_298_);
lean_ctor_set(v___x_300_, 1, v___y_299_);
v___x_301_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__1);
v___x_302_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_302_, 0, v___x_300_);
lean_ctor_set(v___x_302_, 1, v___x_301_);
lean_inc_ref(v_eType_260_);
v___x_303_ = l_Lean_indentExpr(v_eType_260_);
v___x_304_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_304_, 0, v___x_302_);
lean_ctor_set(v___x_304_, 1, v___x_303_);
v___x_305_ = l_Lean_MessageData_note(v___x_304_);
v___y_271_ = v___y_290_;
v___y_272_ = v___y_291_;
v___y_273_ = v___y_292_;
v___y_274_ = v___y_293_;
v___y_275_ = v___y_294_;
v___y_276_ = v___y_295_;
v___y_277_ = v___y_297_;
v___y_278_ = v___y_296_;
v___y_279_ = v___x_305_;
goto v___jp_270_;
}
v___jp_306_:
{
if (!lean_is_scalar(v_conclusionType_x3f_261_))
{
lean_object* v___x_316_; 
v___x_316_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__5);
if (!lean_is_scalar(v_term_x3f_263_))
{
lean_object* v_val_318_; 
v_val_318_ = lean_ctor_get(v_term_x3f_263_, 0);
lean_inc(v_val_318_);
v___y_290_ = v___y_307_;
v___y_291_ = v___y_314_;
v___y_292_ = v___y_312_;
v___y_293_ = v___y_308_;
v___y_294_ = v___y_309_;
v___y_295_ = v___y_310_;
v___y_296_ = v___y_313_;
v___y_297_ = v___y_311_;
v___y_298_ = v___x_316_;
v___y_299_ = v_val_318_;
goto v___jp_289_;
}
else
{
lean_object* v___x_317_; 
v___x_317_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___lam__0___closed__8));
v___y_290_ = v___y_307_;
v___y_291_ = v___y_314_;
v___y_292_ = v___y_312_;
v___y_293_ = v___y_308_;
v___y_294_ = v___y_309_;
v___y_295_ = v___y_310_;
v___y_296_ = v___y_313_;
v___y_297_ = v___y_311_;
v___y_298_ = v___x_316_;
v___y_299_ = v___x_317_;
goto v___jp_289_;
}
}
else
{
lean_object* v___x_315_; 
v___x_315_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3, &l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__3);
v___y_271_ = v___y_307_;
v___y_272_ = v___y_314_;
v___y_273_ = v___y_312_;
v___y_274_ = v___y_308_;
v___y_275_ = v___y_309_;
v___y_276_ = v___y_310_;
v___y_277_ = v___y_311_;
v___y_278_ = v___y_313_;
v___y_279_ = v___x_315_;
goto v___jp_270_;
}
}
v___jp_319_:
{
lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_325_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7));
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v_mvarId_259_);
if (!lean_is_scalar(v_conclusionType_x3f_261_))
{
lean_object* v_val_327_; 
v_val_327_ = lean_ctor_get(v_conclusionType_x3f_261_, 0);
lean_inc(v_val_327_);
v___y_307_ = v_config_320_;
v___y_308_ = v___y_323_;
v___y_309_ = v___y_321_;
v___y_310_ = v___y_324_;
v___y_311_ = v___y_322_;
v___y_312_ = v___x_326_;
v___y_313_ = v___x_325_;
v___y_314_ = v_val_327_;
goto v___jp_306_;
}
else
{
lean_inc_ref(v_eType_260_);
v___y_307_ = v_config_320_;
v___y_308_ = v___y_323_;
v___y_309_ = v___y_321_;
v___y_310_ = v___y_324_;
v___y_311_ = v___y_322_;
v___y_312_ = v___x_326_;
v___y_313_ = v___x_325_;
v___y_314_ = v_eType_260_;
goto v___jp_306_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___boxed(lean_object* v_mvarId_369_, lean_object* v_eType_370_, lean_object* v_conclusionType_x3f_371_, lean_object* v_targetType_372_, lean_object* v_term_x3f_373_, lean_object* v_approx_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
uint8_t v_approx_boxed_380_; lean_object* v_res_381_; 
v_approx_boxed_380_ = lean_unbox(v_approx_374_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg(v_mvarId_369_, v_eType_370_, v_conclusionType_x3f_371_, v_targetType_372_, v_term_x3f_373_, v_approx_boxed_380_, v_a_375_, v_a_376_, v_a_377_, v_a_378_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v_a_378_);
lean_dec_ref(v_a_377_);
lean_dec(v_a_376_);
lean_dec_ref(v_a_375_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError(lean_object* v_00_u03b1_382_, lean_object* v_mvarId_383_, lean_object* v_eType_384_, lean_object* v_conclusionType_x3f_385_, lean_object* v_targetType_386_, lean_object* v_term_x3f_387_, uint8_t v_approx_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
return l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg(v_mvarId_383_, v_eType_384_, v_conclusionType_x3f_385_, v_targetType_386_, v_term_x3f_387_, v_approx_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___boxed(lean_object* v_00_u03b1_396_, lean_object* v_mvarId_397_, lean_object* v_eType_398_, lean_object* v_conclusionType_x3f_399_, lean_object* v_targetType_400_, lean_object* v_term_x3f_401_, lean_object* v_approx_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_){
_start:
{
uint8_t v_approx_boxed_408_; lean_object* v_res_409_; 
v_approx_boxed_408_ = lean_unbox(v_approx_402_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError(v_00_u03b1_396_, v_mvarId_397_, v_eType_398_, v_conclusionType_x3f_399_, v_targetType_400_, v_term_x3f_401_, v_approx_boxed_408_, v_a_403_, v_a_404_, v_a_405_, v_a_406_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0(lean_object* v_a_410_, lean_object* v_snd_411_, lean_object* v_fst_412_, lean_object* v_____r_413_, uint8_t v_progressAfterEx_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v_tag_425_; 
v___x_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_420_, 0, v_a_410_);
v___x_421_ = lean_box(v_progressAfterEx_414_);
v___x_422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_421_);
lean_ctor_set(v___x_422_, 1, v_snd_411_);
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v_fst_412_);
lean_ctor_set(v___x_423_, 1, v___x_422_);
v___x_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_420_);
lean_ctor_set(v___x_424_, 1, v___x_423_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0___boxed(lean_object* v_a_426_, lean_object* v_snd_427_, lean_object* v_fst_428_, lean_object* v_____r_429_, lean_object* v_progressAfterEx_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
uint8_t v_progressAfterEx_boxed_436_; lean_object* v_res_437_; 
v_progressAfterEx_boxed_436_ = lean_unbox(v_progressAfterEx_430_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0(v_a_426_, v_snd_427_, v_fst_428_, v_____r_429_, v_progressAfterEx_boxed_436_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
v_res_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_437_, 0, _res.v0);
}
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
return v_res_437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0(uint8_t v_allowSynthFailures_445_, lean_object* v_tacticName_446_, lean_object* v_mvarId_x3f_447_, lean_object* v_as_448_, size_t v_sz_449_, size_t v_i_450_, lean_object* v_b_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_){
_start:
{
lean_object* v_a_458_; lean_object* v_fst_464_; lean_object* v_fst_465_; lean_object* v_snd_466_; uint8_t v___x_469_; 
v___x_469_ = lean_usize_dec_lt(v_i_450_, v_sz_449_);
if (v___x_469_ == 0)
{
uint8_t v_tag_470_; 
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v_b_451_, v_tag_470_};
return _res;
}
else
{
lean_object* v_snd_471_; lean_object* v_fst_472_; lean_object* v_fst_473_; lean_object* v_snd_474_; lean_object* v_a_475_; lean_object* v_a_477_; lean_object* v___y_485_; lean_object* v___x_533_; 
v_snd_471_ = lean_ctor_get(v_b_451_, 1);
lean_inc(v_snd_471_);
v_fst_472_ = lean_ctor_get(v_b_451_, 0);
lean_inc(v_fst_472_);
lean_dec_ref(v_b_451_);
v_fst_473_ = lean_ctor_get(v_snd_471_, 0);
lean_inc(v_fst_473_);
v_snd_474_ = lean_ctor_get(v_snd_471_, 1);
lean_inc(v_snd_474_);
lean_dec(v_snd_471_);
v_a_475_ = lean_array_uget_borrowed(v_as_448_, v_i_450_);
lean_inc(v_a_475_);
v___x_533_ = lean_infer_type(v_a_475_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
if (lean_ptr_tag(v___x_533_) == 0)
{
lean_object* v_a_534_; lean_object* v___x_535_; lean_object* v___y_536_; uint8_t v___y_537_; 
v_a_534_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_a_534_);
lean_dec_ref_known(v___x_533_, 1);
v___x_535_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v_a_534_, v___x_535_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
if (v___y_537_ == 0)
{
lean_object* v___x_538_; lean_object* v___x_539_; uint8_t v___x_540_; 
v___x_538_ = lean_array_get_size(v_snd_474_);
v___x_539_ = lean_unsigned_to_nat(0u);
v___x_540_ = lean_nat_dec_eq(v___x_538_, v___x_539_);
if (v___x_540_ == 0)
{
lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_541_ = lean_box(0);
lean_inc(v_snd_474_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0(v___y_536_, v_snd_474_, v_fst_472_, v___x_541_, v___x_469_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___x_542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_542_, 0, _res.v0);
}
v___y_485_ = v___x_542_;
goto v___jp_484_;
}
else
{
lean_object* v___x_543_; uint8_t v___x_544_; lean_object* v___x_545_; 
v___x_543_ = lean_box(0);
v___x_544_ = lean_unbox(v_fst_473_);
lean_inc(v_snd_474_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___lam__0(v___y_536_, v_snd_474_, v_fst_472_, v___x_543_, v___x_544_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___x_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_545_, 0, _res.v0);
}
v___y_485_ = v___x_545_;
goto v___jp_484_;
}
}
else
{
lean_dec(v_fst_472_);
v_a_477_ = v___y_536_;
goto v___jp_476_;
}
}
else
{
lean_object* v_a_546_; uint8_t v_tag_547_; 
lean_dec(v_snd_474_);
lean_dec(v_fst_473_);
lean_dec(v_fst_472_);
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_a_546_ = lean_ctor_get(v___x_533_, 0);
lean_inc(v_a_546_);
lean_dec_ref_known(v___x_533_, 1);
v_tag_547_ = 1;
struct lean_results_1 _res = {v_a_546_, v_tag_547_};
return _res;
}
v___jp_476_:
{
uint8_t v___x_478_; 
v___x_478_ = l_Lean_Exception_isInterrupt(v_a_477_);
if (v___x_478_ == 0)
{
uint8_t v___x_479_; 
lean_inc_ref(v_a_477_);
v___x_479_ = l_Lean_Exception_isRuntime(v_a_477_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_480_, 0, v_a_477_);
lean_inc(v_a_475_);
v___x_481_ = lean_array_push(v_snd_474_, v_a_475_);
v_fst_464_ = v___x_480_;
v_fst_465_ = v_fst_473_;
v_snd_466_ = v___x_481_;
goto v___jp_463_;
}
else
{
uint8_t v_tag_482_; 
lean_dec(v_snd_474_);
lean_dec(v_fst_473_);
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_tag_482_ = 1;
struct lean_results_1 _res = {v_a_477_, v_tag_482_};
return _res;
}
}
else
{
uint8_t v_tag_483_; 
lean_dec(v_snd_474_);
lean_dec(v_fst_473_);
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_tag_483_ = 1;
struct lean_results_1 _res = {v_a_477_, v_tag_483_};
return _res;
}
}
v___jp_484_:
{
if (lean_ptr_tag(v___y_485_) == 0)
{
lean_object* v_a_486_; lean_object* v_snd_487_; lean_object* v_snd_488_; lean_object* v_fst_489_; 
lean_dec(v_snd_474_);
lean_dec(v_fst_473_);
v_a_486_ = lean_ctor_get(v___y_485_, 0);
lean_inc(v_a_486_);
lean_dec_ref_known(v___y_485_, 1);
v_snd_487_ = lean_ctor_get(v_a_486_, 1);
lean_inc(v_snd_487_);
v_snd_488_ = lean_ctor_get(v_snd_487_, 1);
lean_inc(v_snd_488_);
v_fst_489_ = lean_ctor_get(v_a_486_, 0);
lean_inc(v_fst_489_);
lean_dec(v_a_486_);
if (lean_obj_tag(v_fst_489_) == 1)
{
lean_object* v_fst_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_527_; 
v_fst_490_ = lean_ctor_get(v_snd_487_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v_snd_487_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; 
v_unused_528_ = lean_ctor_get(v_snd_487_, 1);
lean_dec(v_unused_528_);
v___x_492_ = v_snd_487_;
v_isShared_493_ = v_isSharedCheck_527_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_fst_490_);
lean_dec(v_snd_487_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_527_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v_fst_494_; lean_object* v_snd_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_526_; 
v_fst_494_ = lean_ctor_get(v_snd_488_, 0);
v_snd_495_ = lean_ctor_get(v_snd_488_, 1);
v_isSharedCheck_526_ = !lean_is_exclusive(v_snd_488_);
if (v_isSharedCheck_526_ == 0)
{
v___x_497_ = v_snd_488_;
v_isShared_498_ = v_isSharedCheck_526_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_snd_495_);
lean_inc(v_fst_494_);
lean_dec(v_snd_488_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_526_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v_val_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v_val_499_ = lean_ctor_get(v_fst_489_, 0);
lean_inc(v_val_499_);
lean_dec_ref_known(v_fst_489_, 1);
lean_inc(v_a_475_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_475_, v_val_499_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
uint8_t v___x_502_; 
v___x_502_ = lean_unbox(v___y_500_);
lean_dec(v___y_500_);
if (v___x_502_ == 0)
{
if (v_allowSynthFailures_445_ == 0)
{
lean_object* v___x_503_; lean_object* v___y_504_; uint8_t v___y_505_; 
v___x_503_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___closed__3));
lean_inc(v_mvarId_x3f_447_);
lean_inc(v_tacticName_446_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_446_, v_mvarId_x3f_447_, v___x_503_, v___y_452_, v___y_453_, v___y_454_, v___y_455_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
if (v___y_505_ == 0)
{
lean_object* v___x_507_; 
lean_dec(v___y_504_);
if (v_isShared_498_ == 0)
{
v___x_507_ = v___x_497_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_fst_494_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_snd_495_);
v___x_507_ = v_reuseFailAlloc_511_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
lean_object* v___x_509_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_507_);
v___x_509_ = v___x_492_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_fst_490_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v___x_507_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
v_a_458_ = v___x_509_;
goto v___jp_457_;
}
}
}
else
{
uint8_t v_tag_512_; 
lean_del_object(v___x_497_);
lean_dec(v_snd_495_);
lean_dec(v_fst_494_);
lean_del_object(v___x_492_);
lean_dec(v_fst_490_);
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_504_, v_tag_512_};
return _res;
}
}
else
{
lean_object* v___x_514_; 
if (v_isShared_498_ == 0)
{
v___x_514_ = v___x_497_;
goto v_reusejp_513_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_fst_494_);
lean_ctor_set(v_reuseFailAlloc_518_, 1, v_snd_495_);
v___x_514_ = v_reuseFailAlloc_518_;
goto v_reusejp_513_;
}
v_reusejp_513_:
{
lean_object* v___x_516_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_514_);
v___x_516_ = v___x_492_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_fst_490_);
lean_ctor_set(v_reuseFailAlloc_517_, 1, v___x_514_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
v_a_458_ = v___x_516_;
goto v___jp_457_;
}
}
}
}
else
{
lean_object* v___x_520_; 
if (v_isShared_498_ == 0)
{
v___x_520_ = v___x_497_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_fst_494_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_snd_495_);
v___x_520_ = v_reuseFailAlloc_524_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_522_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_520_);
v___x_522_ = v___x_492_;
goto v_reusejp_521_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_fst_490_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v___x_520_);
v___x_522_ = v_reuseFailAlloc_523_;
goto v_reusejp_521_;
}
v_reusejp_521_:
{
v_a_458_ = v___x_522_;
goto v___jp_457_;
}
}
}
}
else
{
uint8_t v_tag_525_; 
lean_del_object(v___x_497_);
lean_dec(v_snd_495_);
lean_dec(v_fst_494_);
lean_del_object(v___x_492_);
lean_dec(v_fst_490_);
lean_dec(v_mvarId_x3f_447_);
lean_dec(v_tacticName_446_);
v_tag_525_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_525_};
return _res;
}
}
}
}
else
{
lean_object* v_fst_529_; lean_object* v_fst_530_; lean_object* v_snd_531_; 
lean_dec(v_fst_489_);
v_fst_529_ = lean_ctor_get(v_snd_487_, 0);
lean_inc(v_fst_529_);
lean_dec(v_snd_487_);
v_fst_530_ = lean_ctor_get(v_snd_488_, 0);
lean_inc(v_fst_530_);
v_snd_531_ = lean_ctor_get(v_snd_488_, 1);
lean_inc(v_snd_531_);
lean_dec(v_snd_488_);
v_fst_464_ = v_fst_529_;
v_fst_465_ = v_fst_530_;
v_snd_466_ = v_snd_531_;
goto v___jp_463_;
}
}
else
{
lean_object* v_a_532_; 
v_a_532_ = lean_ctor_get(v___y_485_, 0);
lean_inc(v_a_532_);
lean_dec_ref_known(v___y_485_, 1);
v_a_477_ = v_a_532_;
goto v___jp_476_;
}
}
}
v___jp_457_:
{
size_t v___x_459_; size_t v___x_460_; 
v___x_459_ = ((size_t)1ULL);
v___x_460_ = lean_usize_add(v_i_450_, v___x_459_);
v_i_450_ = v___x_460_;
v_b_451_ = v_a_458_;
goto _start;
}
v___jp_463_:
{
lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_467_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_467_, 0, v_fst_465_);
lean_ctor_set(v___x_467_, 1, v_snd_466_);
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v_fst_464_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
v_a_458_ = v___x_468_;
goto v___jp_457_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0___boxed(lean_object* v_allowSynthFailures_548_, lean_object* v_tacticName_549_, lean_object* v_mvarId_x3f_550_, lean_object* v_as_551_, lean_object* v_sz_552_, lean_object* v_i_553_, lean_object* v_b_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_){
_start:
{
uint8_t v_allowSynthFailures_boxed_560_; size_t v_sz_boxed_561_; size_t v_i_boxed_562_; lean_object* v_res_563_; 
v_allowSynthFailures_boxed_560_ = lean_unbox(v_allowSynthFailures_548_);
v_sz_boxed_561_ = lean_unbox_usize(v_sz_552_);
lean_dec(v_sz_552_);
v_i_boxed_562_ = lean_unbox_usize(v_i_553_);
lean_dec(v_i_553_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0(v_allowSynthFailures_boxed_560_, v_tacticName_549_, v_mvarId_x3f_550_, v_as_551_, v_sz_boxed_561_, v_i_boxed_562_, v_b_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v_res_563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_563_, 0, _res.v0);
}
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
lean_dec_ref(v_as_551_);
return v_res_563_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step(lean_object* v_tacticName_573_, lean_object* v_mvarId_x3f_574_, uint8_t v_allowSynthFailures_575_, lean_object* v_mvars_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
lean_object* v_postponed_582_; lean_object* v___x_583_; size_t v_sz_584_; size_t v___x_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
v_postponed_582_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0));
v___x_583_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__2));
v_sz_584_ = lean_array_size(v_mvars_576_);
v___x_585_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step_spec__0(v_allowSynthFailures_575_, v_tacticName_573_, v_mvarId_x3f_574_, v_mvars_576_, v_sz_584_, v___x_585_, v___x_583_, v_a_577_, v_a_578_, v_a_579_, v_a_580_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
lean_object* v_fst_588_; 
v_fst_588_ = lean_ctor_get(v___y_586_, 0);
lean_inc(v_fst_588_);
if (lean_obj_tag(v_fst_588_) == 1)
{
lean_object* v_snd_589_; lean_object* v_fst_590_; uint8_t v___x_591_; 
v_snd_589_ = lean_ctor_get(v___y_586_, 1);
lean_inc(v_snd_589_);
lean_dec(v___y_586_);
v_fst_590_ = lean_ctor_get(v_snd_589_, 0);
v___x_591_ = lean_unbox(v_fst_590_);
if (v___x_591_ == 0)
{
lean_dec(v_snd_589_);
if (v_allowSynthFailures_575_ == 0)
{
lean_object* v_val_592_; uint8_t v_tag_593_; 
v_val_592_ = lean_ctor_get(v_fst_588_, 0);
lean_inc(v_val_592_);
lean_dec_ref_known(v_fst_588_, 1);
v_tag_593_ = 1;
struct lean_results_1 _res = {v_val_592_, v_tag_593_};
return _res;
}
else
{
uint8_t v_tag_594_; 
lean_dec_ref_known(v_fst_588_, 1);
v_tag_594_ = 0;
struct lean_results_1 _res = {v_postponed_582_, v_tag_594_};
return _res;
}
}
else
{
lean_object* v_snd_595_; uint8_t v_tag_596_; 
lean_dec_ref_known(v_fst_588_, 1);
v_snd_595_ = lean_ctor_get(v_snd_589_, 1);
lean_inc(v_snd_595_);
lean_dec(v_snd_589_);
v_tag_596_ = 0;
struct lean_results_1 _res = {v_snd_595_, v_tag_596_};
return _res;
}
}
else
{
uint8_t v_tag_597_; 
lean_dec(v_fst_588_);
lean_dec(v___y_586_);
v_tag_597_ = 0;
struct lean_results_1 _res = {v_postponed_582_, v_tag_597_};
return _res;
}
}
else
{
uint8_t v_tag_598_; 
v_tag_598_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_598_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___boxed(lean_object* v_tacticName_599_, lean_object* v_mvarId_x3f_600_, lean_object* v_allowSynthFailures_601_, lean_object* v_mvars_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_){
_start:
{
uint8_t v_allowSynthFailures_boxed_608_; lean_object* v_res_609_; 
v_allowSynthFailures_boxed_608_ = lean_unbox(v_allowSynthFailures_601_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step(v_tacticName_599_, v_mvarId_x3f_600_, v_allowSynthFailures_boxed_608_, v_mvars_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v_a_606_);
lean_dec_ref(v_a_605_);
lean_dec(v_a_604_);
lean_dec_ref(v_a_603_);
lean_dec_ref(v_mvars_602_);
return v_res_609_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_610_, lean_object* v_k_611_, uint8_t v_miss_612_, size_t v_i_613_){
_start:
{
size_t v___x_614_; uint8_t v___x_615_; 
v___x_614_ = lean_array_size(v_keys_610_);
v___x_615_ = lean_usize_dec_lt(v_i_613_, v___x_614_);
if (v___x_615_ == 0)
{
return v_miss_612_;
}
else
{
lean_object* v_key_616_; uint8_t v___x_617_; 
v_key_616_ = lean_array_uget_borrowed(v_keys_610_, v_i_613_);
v___x_617_ = l_Lean_instBEqMVarId_beq(v_k_611_, v_key_616_);
if (v___x_617_ == 0)
{
size_t v___x_618_; size_t v___x_619_; 
v___x_618_ = ((size_t)1ULL);
v___x_619_ = lean_usize_add(v_i_613_, v___x_618_);
v_i_613_ = v___x_619_;
goto _start;
}
else
{
return v___x_617_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_621_, lean_object* v_k_622_, lean_object* v_miss_623_, lean_object* v_i_624_){
_start:
{
uint8_t v_miss_boxed_625_; size_t v_i_boxed_626_; uint8_t v_res_627_; lean_object* v_r_628_; 
v_miss_boxed_625_ = lean_unbox(v_miss_623_);
v_i_boxed_626_ = lean_unbox_usize(v_i_624_);
lean_dec(v_i_624_);
v_res_627_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_621_, v_k_622_, v_miss_boxed_625_, v_i_boxed_626_);
lean_dec(v_k_622_);
lean_dec_ref(v_keys_621_);
v_r_628_ = lean_box(v_res_627_);
return v_r_628_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg(lean_object* v_x_629_, size_t v_x_630_, lean_object* v_x_631_){
_start:
{
if (lean_ptr_tag(v_x_629_) == 0)
{
lean_object* v_es_632_; lean_object* v___x_633_; size_t v___x_634_; size_t v___x_635_; lean_object* v_j_636_; lean_object* v___x_637_; 
v_es_632_ = lean_ctor_get(v_x_629_, 0);
v___x_633_ = lean_box(2);
v___x_634_ = ((size_t)31ULL);
v___x_635_ = lean_usize_land(v_x_630_, v___x_634_);
v_j_636_ = lean_usize_to_nat(v___x_635_);
v___x_637_ = lean_array_get_borrowed(v___x_633_, v_es_632_, v_j_636_);
lean_dec(v_j_636_);
switch(lean_obj_tag(v___x_637_))
{
case 0:
{
lean_object* v_key_638_; uint8_t v___x_639_; 
v_key_638_ = lean_ctor_get(v___x_637_, 0);
v___x_639_ = l_Lean_instBEqMVarId_beq(v_x_631_, v_key_638_);
return v___x_639_;
}
case 1:
{
lean_object* v_node_640_; size_t v___x_641_; size_t v___x_642_; 
v_node_640_ = lean_ctor_get(v___x_637_, 0);
v___x_641_ = ((size_t)5ULL);
v___x_642_ = lean_usize_shift_right(v_x_630_, v___x_641_);
v_x_629_ = v_node_640_;
v_x_630_ = v___x_642_;
goto _start;
}
case 2:
{
uint8_t v___x_644_; 
v___x_644_ = 0;
return v___x_644_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_645_; uint8_t v___x_646_; size_t v_i_647_; uint8_t v___x_648_; 
v_ks_645_ = lean_ctor_get(v_x_629_, 0);
v___x_646_ = 0;
v_i_647_ = ((size_t)0ULL);
v___x_648_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_645_, v_x_631_, v___x_646_, v_i_647_);
return v___x_648_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_649_, lean_object* v_x_650_, lean_object* v_x_651_){
_start:
{
size_t v_x_2077__boxed_652_; uint8_t v_res_653_; lean_object* v_r_654_; 
v_x_2077__boxed_652_ = lean_unbox_usize(v_x_650_);
lean_dec(v_x_650_);
v_res_653_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg(v_x_649_, v_x_2077__boxed_652_, v_x_651_);
lean_dec(v_x_651_);
lean_dec_ref(v_x_649_);
v_r_654_ = lean_box(v_res_653_);
return v_r_654_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg(lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
uint64_t v___x_657_; size_t v___x_658_; uint8_t v___x_659_; 
v___x_657_ = l_Lean_instHashableMVarId_hash(v_x_656_);
v___x_658_ = lean_uint64_to_usize(v___x_657_);
v___x_659_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg(v_x_655_, v___x_658_, v_x_656_);
return v___x_659_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg___boxed(lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
uint8_t v_res_662_; lean_object* v_r_663_; 
v_res_662_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg(v_x_660_, v_x_661_);
lean_dec(v_x_661_);
lean_dec_ref(v_x_660_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(lean_object* v_mvarId_664_, lean_object* v___y_665_){
_start:
{
lean_object* v___x_667_; lean_object* v_mctx_668_; lean_object* v_eAssignment_669_; uint8_t v___x_670_; uint8_t v_tag_671_; lean_object* v___x_672_; 
v___x_667_ = lean_st_ref_get(v___y_665_);
v_mctx_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc_ref(v_mctx_668_);
lean_dec(v___x_667_);
v_eAssignment_669_ = lean_ctor_get(v_mctx_668_, 8);
lean_inc_ref(v_eAssignment_669_);
lean_dec_ref(v_mctx_668_);
v___x_670_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg(v_eAssignment_669_, v_mvarId_664_);
lean_dec_ref(v_eAssignment_669_);
v_tag_671_ = 0;
v___x_672_ = lean_box(v___x_670_);
struct lean_results_1 _res = {v___x_672_, v_tag_671_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg___boxed(lean_object* v_mvarId_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(v_mvarId_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec(v_mvarId_673_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1(uint8_t v_synthAssignedInstances_677_, lean_object* v_as_678_, size_t v_sz_679_, size_t v_i_680_, lean_object* v_b_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_a_688_; uint8_t v___x_693_; 
v___x_693_ = lean_usize_dec_lt(v_i_680_, v_sz_679_);
if (v___x_693_ == 0)
{
uint8_t v_tag_694_; 
v_tag_694_ = 0;
struct lean_results_1 _res = {v_b_681_, v_tag_694_};
return _res;
}
else
{
lean_object* v_snd_695_; lean_object* v_fst_696_; lean_object* v___x_698_; uint8_t v_isShared_699_; uint8_t v_isSharedCheck_738_; 
v_snd_695_ = lean_ctor_get(v_b_681_, 1);
v_fst_696_ = lean_ctor_get(v_b_681_, 0);
v_isSharedCheck_738_ = !lean_is_exclusive(v_b_681_);
if (v_isSharedCheck_738_ == 0)
{
v___x_698_ = v_b_681_;
v_isShared_699_ = v_isSharedCheck_738_;
goto v_resetjp_697_;
}
else
{
lean_inc(v_snd_695_);
lean_inc(v_fst_696_);
lean_dec(v_b_681_);
v___x_698_ = lean_box(0);
v_isShared_699_ = v_isSharedCheck_738_;
goto v_resetjp_697_;
}
v_resetjp_697_:
{
lean_object* v_array_700_; lean_object* v_start_701_; lean_object* v_stop_702_; uint8_t v___x_703_; 
v_array_700_ = lean_ctor_get(v_snd_695_, 0);
v_start_701_ = lean_ctor_get(v_snd_695_, 1);
v_stop_702_ = lean_ctor_get(v_snd_695_, 2);
v___x_703_ = lean_nat_dec_lt(v_start_701_, v_stop_702_);
if (v___x_703_ == 0)
{
lean_object* v___x_705_; 
if (v_isShared_699_ == 0)
{
v___x_705_ = v___x_698_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_fst_696_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_snd_695_);
v___x_705_ = v_reuseFailAlloc_707_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
uint8_t v_tag_706_; 
v_tag_706_ = 0;
struct lean_results_1 _res = {v___x_705_, v_tag_706_};
return _res;
}
}
else
{
lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_734_; 
lean_inc(v_stop_702_);
lean_inc(v_start_701_);
lean_inc_ref(v_array_700_);
v_isSharedCheck_734_ = !lean_is_exclusive(v_snd_695_);
if (v_isSharedCheck_734_ == 0)
{
lean_object* v_unused_735_; lean_object* v_unused_736_; lean_object* v_unused_737_; 
v_unused_735_ = lean_ctor_get(v_snd_695_, 2);
lean_dec(v_unused_735_);
v_unused_736_ = lean_ctor_get(v_snd_695_, 1);
lean_dec(v_unused_736_);
v_unused_737_ = lean_ctor_get(v_snd_695_, 0);
lean_dec(v_unused_737_);
v___x_709_ = v_snd_695_;
v_isShared_710_ = v_isSharedCheck_734_;
goto v_resetjp_708_;
}
else
{
lean_dec(v_snd_695_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_734_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_715_; 
v___x_711_ = lean_array_fget(v_array_700_, v_start_701_);
v___x_712_ = lean_unsigned_to_nat(1u);
v___x_713_ = lean_nat_add(v_start_701_, v___x_712_);
lean_dec(v_start_701_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 1, v___x_713_);
v___x_715_ = v___x_709_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_array_700_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v___x_713_);
lean_ctor_set(v_reuseFailAlloc_733_, 2, v_stop_702_);
v___x_715_ = v_reuseFailAlloc_733_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
uint8_t v___x_716_; uint8_t v___x_717_; 
v___x_716_ = lean_unbox(v___x_711_);
lean_dec(v___x_711_);
v___x_717_ = l_Lean_BinderInfo_isInstImplicit(v___x_716_);
if (v___x_717_ == 0)
{
lean_object* v___x_719_; 
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v___x_715_);
v___x_719_ = v___x_698_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_fst_696_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v___x_715_);
v___x_719_ = v_reuseFailAlloc_720_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
v_a_688_ = v___x_719_;
goto v___jp_687_;
}
}
else
{
lean_object* v_a_721_; lean_object* v___x_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v_a_721_ = lean_array_uget_borrowed(v_as_678_, v_i_680_);
v___x_722_ = l_Lean_Expr_mvarId_x21(v_a_721_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(v___x_722_, v___y_683_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
lean_dec(v___x_722_);
if (v___y_724_ == 0)
{
if (v_synthAssignedInstances_677_ == 0)
{
uint8_t v___x_730_; 
v___x_730_ = lean_unbox(v___y_723_);
lean_dec(v___y_723_);
if (v___x_730_ == 0)
{
goto v___jp_725_;
}
else
{
lean_object* v___x_731_; 
lean_del_object(v___x_698_);
v___x_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_731_, 0, v_fst_696_);
lean_ctor_set(v___x_731_, 1, v___x_715_);
v_a_688_ = v___x_731_;
goto v___jp_687_;
}
}
else
{
lean_dec(v___y_723_);
goto v___jp_725_;
}
v___jp_725_:
{
lean_object* v___x_726_; lean_object* v___x_728_; 
lean_inc(v_a_721_);
v___x_726_ = lean_array_push(v_fst_696_, v_a_721_);
if (v_isShared_699_ == 0)
{
lean_ctor_set(v___x_698_, 1, v___x_715_);
lean_ctor_set(v___x_698_, 0, v___x_726_);
v___x_728_ = v___x_698_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_726_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v___x_715_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
v_a_688_ = v___x_728_;
goto v___jp_687_;
}
}
}
else
{
uint8_t v_tag_732_; 
lean_dec_ref(v___x_715_);
lean_del_object(v___x_698_);
lean_dec(v_fst_696_);
v_tag_732_ = 1;
struct lean_results_1 _res = {v___y_723_, v_tag_732_};
return _res;
}
}
}
}
}
}
}
v___jp_687_:
{
size_t v___x_689_; size_t v___x_690_; 
v___x_689_ = ((size_t)1ULL);
v___x_690_ = lean_usize_add(v_i_680_, v___x_689_);
v_i_680_ = v___x_690_;
v_b_681_ = v_a_688_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1___boxed(lean_object* v_synthAssignedInstances_739_, lean_object* v_as_740_, lean_object* v_sz_741_, lean_object* v_i_742_, lean_object* v_b_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_){
_start:
{
uint8_t v_synthAssignedInstances_boxed_749_; size_t v_sz_boxed_750_; size_t v_i_boxed_751_; lean_object* v_res_752_; 
v_synthAssignedInstances_boxed_749_ = lean_unbox(v_synthAssignedInstances_739_);
v_sz_boxed_750_ = lean_unbox_usize(v_sz_741_);
lean_dec(v_sz_741_);
v_i_boxed_751_ = lean_unbox_usize(v_i_742_);
lean_dec(v_i_742_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1(v_synthAssignedInstances_boxed_749_, v_as_740_, v_sz_boxed_750_, v_i_boxed_751_, v_b_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v_res_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_752_, 0, _res.v0);
}
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec_ref(v___y_744_);
lean_dec_ref(v_as_740_);
return v_res_752_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg(lean_object* v_tacticName_753_, lean_object* v_mvarId_x3f_754_, uint8_t v_allowSynthFailures_755_, lean_object* v_a_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_762_ = lean_array_get_size(v_a_756_);
v___x_763_ = lean_unsigned_to_nat(0u);
v___x_764_ = lean_nat_dec_eq(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___y_765_; uint8_t v___y_766_; 
lean_inc(v_mvarId_x3f_754_);
lean_inc(v_tacticName_753_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step(v_tacticName_753_, v_mvarId_x3f_754_, v_allowSynthFailures_755_, v_a_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
lean_dec_ref(v_a_756_);
if (v___y_766_ == 0)
{
v_a_756_ = v___y_765_;
goto _start;
}
else
{
lean_dec(v_mvarId_x3f_754_);
lean_dec(v_tacticName_753_);
struct lean_results_1 _res = {v___y_765_, v___y_766_};
return _res;
}
}
else
{
uint8_t v_tag_769_; 
lean_dec(v_mvarId_x3f_754_);
lean_dec(v_tacticName_753_);
v_tag_769_ = 0;
struct lean_results_1 _res = {v_a_756_, v_tag_769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg___boxed(lean_object* v_tacticName_770_, lean_object* v_mvarId_x3f_771_, lean_object* v_allowSynthFailures_772_, lean_object* v_a_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
uint8_t v_allowSynthFailures_boxed_779_; lean_object* v_res_780_; 
v_allowSynthFailures_boxed_779_ = lean_unbox(v_allowSynthFailures_772_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg(v_tacticName_770_, v_mvarId_x3f_771_, v_allowSynthFailures_boxed_779_, v_a_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_synthAppInstances(lean_object* v_tacticName_781_, lean_object* v_mvarId_x3f_782_, lean_object* v_mvarsNew_783_, lean_object* v_binderInfos_784_, uint8_t v_synthAssignedInstances_785_, uint8_t v_allowSynthFailures_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_){
_start:
{
lean_object* v___x_792_; lean_object* v_todo_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; size_t v_sz_797_; size_t v___x_798_; lean_object* v___y_799_; uint8_t v___y_800_; 
v___x_792_ = lean_unsigned_to_nat(0u);
v_todo_793_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0));
v___x_794_ = lean_array_get_size(v_binderInfos_784_);
v___x_795_ = l_Array_toSubarray___redArg(v_binderInfos_784_, v___x_792_, v___x_794_);
v___x_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_796_, 0, v_todo_793_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
v_sz_797_ = lean_array_size(v_mvarsNew_783_);
v___x_798_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_synthAppInstances_spec__1(v_synthAssignedInstances_785_, v_mvarsNew_783_, v_sz_797_, v___x_798_, v___x_796_, v_a_787_, v_a_788_, v_a_789_, v_a_790_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
lean_object* v_fst_801_; lean_object* v___y_802_; uint8_t v___y_803_; 
v_fst_801_ = lean_ctor_get(v___y_799_, 0);
lean_inc(v_fst_801_);
lean_dec(v___y_799_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg(v_tacticName_781_, v_mvarId_x3f_782_, v_allowSynthFailures_786_, v_fst_801_, v_a_787_, v_a_788_, v_a_789_, v_a_790_);
v___y_802_ = _res.v0;
v___y_803_ = _res.v1;
}
if (v___y_803_ == 0)
{
lean_object* v___x_804_; uint8_t v_tag_805_; 
lean_dec(v___y_802_);
v___x_804_ = lean_box(0);
v_tag_805_ = 0;
struct lean_results_1 _res = {v___x_804_, v_tag_805_};
return _res;
}
else
{
uint8_t v_tag_806_; 
v_tag_806_ = 1;
struct lean_results_1 _res = {v___y_802_, v_tag_806_};
return _res;
}
}
else
{
uint8_t v_tag_807_; 
lean_dec(v_mvarId_x3f_782_);
lean_dec(v_tacticName_781_);
v_tag_807_ = 1;
struct lean_results_1 _res = {v___y_799_, v_tag_807_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_synthAppInstances___boxed(lean_object* v_tacticName_808_, lean_object* v_mvarId_x3f_809_, lean_object* v_mvarsNew_810_, lean_object* v_binderInfos_811_, lean_object* v_synthAssignedInstances_812_, lean_object* v_allowSynthFailures_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
uint8_t v_synthAssignedInstances_boxed_819_; uint8_t v_allowSynthFailures_boxed_820_; lean_object* v_res_821_; 
v_synthAssignedInstances_boxed_819_ = lean_unbox(v_synthAssignedInstances_812_);
v_allowSynthFailures_boxed_820_ = lean_unbox(v_allowSynthFailures_813_);
{
struct lean_results_1 _res = l_Lean_Meta_synthAppInstances(v_tacticName_808_, v_mvarId_x3f_809_, v_mvarsNew_810_, v_binderInfos_811_, v_synthAssignedInstances_boxed_819_, v_allowSynthFailures_boxed_820_, v_a_814_, v_a_815_, v_a_816_, v_a_817_);
v_res_821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_821_, 0, _res.v0);
}
lean_dec(v_a_817_);
lean_dec_ref(v_a_816_);
lean_dec(v_a_815_);
lean_dec_ref(v_a_814_);
lean_dec_ref(v_mvarsNew_810_);
return v_res_821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0(lean_object* v_mvarId_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(v_mvarId_822_, v___y_824_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___boxed(lean_object* v_mvarId_830_, lean_object* v___y_831_, lean_object* v___y_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_){
_start:
{
lean_object* v_res_836_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0(v_mvarId_830_, v___y_831_, v___y_832_, v___y_833_, v___y_834_);
v_res_836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_836_, 0, _res.v0);
}
lean_dec(v___y_834_);
lean_dec_ref(v___y_833_);
lean_dec(v___y_832_);
lean_dec_ref(v___y_831_);
lean_dec(v_mvarId_830_);
return v_res_836_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2(lean_object* v_tacticName_837_, lean_object* v_mvarId_x3f_838_, uint8_t v_allowSynthFailures_839_, lean_object* v_inst_840_, lean_object* v_a_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___redArg(v_tacticName_837_, v_mvarId_x3f_838_, v_allowSynthFailures_839_, v_a_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2___boxed(lean_object* v_tacticName_849_, lean_object* v_mvarId_x3f_850_, lean_object* v_allowSynthFailures_851_, lean_object* v_inst_852_, lean_object* v_a_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
uint8_t v_allowSynthFailures_boxed_859_; lean_object* v_res_860_; 
v_allowSynthFailures_boxed_859_ = lean_unbox(v_allowSynthFailures_851_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_synthAppInstances_spec__2(v_tacticName_849_, v_mvarId_x3f_850_, v_allowSynthFailures_boxed_859_, v_inst_852_, v_a_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_860_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
return v_res_860_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0(lean_object* v_00_u03b2_861_, lean_object* v_x_862_, lean_object* v_x_863_){
_start:
{
uint8_t v___x_864_; 
v___x_864_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___redArg(v_x_862_, v_x_863_);
return v___x_864_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0___boxed(lean_object* v_00_u03b2_865_, lean_object* v_x_866_, lean_object* v_x_867_){
_start:
{
uint8_t v_res_868_; lean_object* v_r_869_; 
v_res_868_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0(v_00_u03b2_865_, v_x_866_, v_x_867_);
lean_dec(v_x_867_);
lean_dec_ref(v_x_866_);
v_r_869_ = lean_box(v_res_868_);
return v_r_869_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_870_, lean_object* v_x_871_, size_t v_x_872_, lean_object* v_x_873_){
_start:
{
uint8_t v___x_874_; 
v___x_874_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___redArg(v_x_871_, v_x_872_, v_x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_875_, lean_object* v_x_876_, lean_object* v_x_877_, lean_object* v_x_878_){
_start:
{
size_t v_x_2385__boxed_879_; uint8_t v_res_880_; lean_object* v_r_881_; 
v_x_2385__boxed_879_ = lean_unbox_usize(v_x_877_);
lean_dec(v_x_877_);
v_res_880_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1(v_00_u03b2_875_, v_x_876_, v_x_2385__boxed_879_, v_x_878_);
lean_dec(v_x_878_);
lean_dec_ref(v_x_876_);
v_r_881_ = lean_box(v_res_880_);
return v_r_881_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_882_, lean_object* v_keys_883_, lean_object* v_vals_884_, lean_object* v_heq_885_, lean_object* v_k_886_, uint8_t v_miss_887_, size_t v_i_888_){
_start:
{
uint8_t v___x_889_; 
v___x_889_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_883_, v_k_886_, v_miss_887_, v_i_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_890_, lean_object* v_keys_891_, lean_object* v_vals_892_, lean_object* v_heq_893_, lean_object* v_k_894_, lean_object* v_miss_895_, lean_object* v_i_896_){
_start:
{
uint8_t v_miss_boxed_897_; size_t v_i_boxed_898_; uint8_t v_res_899_; lean_object* v_r_900_; 
v_miss_boxed_897_ = lean_unbox(v_miss_895_);
v_i_boxed_898_ = lean_unbox_usize(v_i_896_);
lean_dec(v_i_896_);
v_res_899_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_890_, v_keys_891_, v_vals_892_, v_heq_893_, v_k_894_, v_miss_boxed_897_, v_i_boxed_898_);
lean_dec(v_k_894_);
lean_dec_ref(v_vals_892_);
lean_dec_ref(v_keys_891_);
v_r_900_ = lean_box(v_res_899_);
return v_r_900_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg(lean_object* v_newMVars_901_, lean_object* v_binderInfos_902_, lean_object* v_a_903_, lean_object* v_n_904_, lean_object* v_i_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
lean_object* v_zero_911_; uint8_t v_isZero_912_; 
v_zero_911_ = lean_unsigned_to_nat(0u);
v_isZero_912_ = lean_nat_dec_eq(v_i_905_, v_zero_911_);
if (v_isZero_912_ == 1)
{
lean_object* v___x_913_; uint8_t v_tag_914_; 
lean_dec(v_i_905_);
lean_dec(v_a_903_);
v___x_913_ = lean_box(0);
v_tag_914_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_914_};
return _res;
}
else
{
uint8_t v___x_915_; lean_object* v_one_916_; lean_object* v_n_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___y_922_; uint8_t v___y_923_; uint8_t v___x_924_; 
v___x_915_ = 0;
v_one_916_ = lean_unsigned_to_nat(1u);
v_n_917_ = lean_nat_sub(v_i_905_, v_one_916_);
lean_dec(v_i_905_);
v___x_918_ = lean_nat_sub(v_n_904_, v_n_917_);
v___x_919_ = lean_nat_sub(v___x_918_, v_one_916_);
lean_dec(v___x_918_);
v___x_920_ = lean_array_fget_borrowed(v_newMVars_901_, v___x_919_);
v___x_921_ = l_Lean_Expr_mvarId_x21(v___x_920_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(v___x_921_, v___y_907_);
v___y_922_ = _res.v0;
v___y_923_ = _res.v1;
}
v___x_924_ = lean_unbox(v___y_922_);
lean_dec(v___y_922_);
if (v___x_924_ == 0)
{
lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; uint8_t v___x_928_; 
v___x_925_ = lean_box(v___x_915_);
v___x_926_ = lean_array_get(v___x_925_, v_binderInfos_902_, v___x_919_);
lean_dec(v___x_919_);
lean_dec(v___x_925_);
v___x_927_ = lean_unbox(v___x_926_);
lean_dec(v___x_926_);
v___x_928_ = l_Lean_BinderInfo_isInstImplicit(v___x_927_);
if (v___x_928_ == 0)
{
lean_object* v___y_929_; uint8_t v___y_930_; 
lean_inc(v___x_921_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v___x_921_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
if (v___y_930_ == 0)
{
lean_object* v___x_931_; lean_object* v___y_932_; uint8_t v___y_933_; 
lean_inc(v_a_903_);
v___x_931_ = l_Lean_Meta_appendTag(v_a_903_, v___y_929_);
lean_dec(v___y_929_);
{
struct lean_results_1 _res = l_Lean_MVarId_setTag___redArg(v___x_921_, v___x_931_, v___y_907_);
v___y_932_ = _res.v0;
v___y_933_ = _res.v1;
}
if (v___y_933_ == 0)
{
lean_dec(v___y_932_);
v_i_905_ = v_n_917_;
goto _start;
}
else
{
lean_dec(v_n_917_);
lean_dec(v_a_903_);
struct lean_results_1 _res = {v___y_932_, v___y_933_};
return _res;
}
}
else
{
uint8_t v_tag_936_; 
lean_dec(v___x_921_);
lean_dec(v_n_917_);
lean_dec(v_a_903_);
v_tag_936_ = 1;
struct lean_results_1 _res = {v___y_929_, v_tag_936_};
return _res;
}
}
else
{
lean_dec(v___x_921_);
v_i_905_ = v_n_917_;
goto _start;
}
}
else
{
lean_dec(v___x_921_);
lean_dec(v___x_919_);
v_i_905_ = v_n_917_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg___boxed(lean_object* v_newMVars_941_, lean_object* v_binderInfos_942_, lean_object* v_a_943_, lean_object* v_n_944_, lean_object* v_i_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v_res_951_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg(v_newMVars_941_, v_binderInfos_942_, v_a_943_, v_n_944_, v_i_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_951_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_951_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v_n_944_);
lean_dec_ref(v_binderInfos_942_);
lean_dec_ref(v_newMVars_941_);
return v_res_951_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_appendParentTag(lean_object* v_mvarId_952_, lean_object* v_newMVars_953_, lean_object* v_binderInfos_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_){
_start:
{
lean_object* v___x_960_; lean_object* v___y_961_; uint8_t v___y_962_; 
v___x_960_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_952_, v_a_955_, v_a_956_, v_a_957_, v_a_958_);
v___y_961_ = _res.v0;
v___y_962_ = _res.v1;
}
if (v___y_962_ == 0)
{
lean_object* v___x_963_; lean_object* v___x_964_; uint8_t v___x_965_; 
v___x_963_ = lean_array_get_size(v_newMVars_953_);
v___x_964_ = lean_unsigned_to_nat(1u);
v___x_965_ = lean_nat_dec_eq(v___x_963_, v___x_964_);
if (v___x_965_ == 0)
{
uint8_t v___x_966_; 
v___x_966_ = l_Lean_Name_isAnonymous(v___y_961_);
if (v___x_966_ == 0)
{
return l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg(v_newMVars_953_, v_binderInfos_954_, v___y_961_, v___x_963_, v___x_963_, v_a_955_, v_a_956_, v_a_957_, v_a_958_);
}
else
{
lean_object* v___x_969_; uint8_t v_tag_970_; 
lean_dec(v___y_961_);
v___x_969_ = lean_box(0);
v_tag_970_ = 0;
struct lean_results_1 _res = {v___x_969_, v_tag_970_};
return _res;
}
}
else
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v___x_971_ = lean_unsigned_to_nat(0u);
v___x_972_ = lean_array_get_borrowed(v___x_960_, v_newMVars_953_, v___x_971_);
v___x_973_ = l_Lean_Expr_mvarId_x21(v___x_972_);
return l_Lean_MVarId_setTag___redArg(v___x_973_, v___y_961_, v_a_956_);
}
}
else
{
uint8_t v_tag_976_; 
v_tag_976_ = 1;
struct lean_results_1 _res = {v___y_961_, v_tag_976_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendParentTag___boxed(lean_object* v_mvarId_977_, lean_object* v_newMVars_978_, lean_object* v_binderInfos_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_Meta_appendParentTag(v_mvarId_977_, v_newMVars_978_, v_binderInfos_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
lean_dec_ref(v_binderInfos_979_);
lean_dec_ref(v_newMVars_978_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0(lean_object* v_newMVars_986_, lean_object* v_binderInfos_987_, lean_object* v_a_988_, lean_object* v_n_989_, lean_object* v_i_990_, lean_object* v_a_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
return l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___redArg(v_newMVars_986_, v_binderInfos_987_, v_a_988_, v_n_989_, v_i_990_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0___boxed(lean_object* v_newMVars_999_, lean_object* v_binderInfos_1000_, lean_object* v_a_1001_, lean_object* v_n_1002_, lean_object* v_i_1003_, lean_object* v_a_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_){
_start:
{
lean_object* v_res_1010_; 
{
struct lean_results_1 _res = l___private_Init_Data_Nat_Control_0__Nat_forM_loop___at___00Lean_Meta_appendParentTag_spec__0(v_newMVars_999_, v_binderInfos_1000_, v_a_1001_, v_n_1002_, v_i_1003_, v_a_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_);
v_res_1010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1010_, 0, _res.v0);
}
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec_ref(v___y_1005_);
lean_dec(v_n_1002_);
lean_dec_ref(v_binderInfos_1000_);
lean_dec_ref(v_newMVars_999_);
return v_res_1010_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_postprocessAppMVars(lean_object* v_tacticName_1011_, lean_object* v_mvarId_1012_, lean_object* v_newMVars_1013_, lean_object* v_binderInfos_1014_, uint8_t v_synthAssignedInstances_1015_, uint8_t v_allowSynthFailures_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v___x_1022_; 
v___x_1022_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1022_, 0, v_mvarId_1012_);
return l_Lean_Meta_synthAppInstances(v_tacticName_1011_, v___x_1022_, v_newMVars_1013_, v_binderInfos_1014_, v_synthAssignedInstances_1015_, v_allowSynthFailures_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_postprocessAppMVars___boxed(lean_object* v_tacticName_1025_, lean_object* v_mvarId_1026_, lean_object* v_newMVars_1027_, lean_object* v_binderInfos_1028_, lean_object* v_synthAssignedInstances_1029_, lean_object* v_allowSynthFailures_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_){
_start:
{
uint8_t v_synthAssignedInstances_boxed_1036_; uint8_t v_allowSynthFailures_boxed_1037_; lean_object* v_res_1038_; 
v_synthAssignedInstances_boxed_1036_ = lean_unbox(v_synthAssignedInstances_1029_);
v_allowSynthFailures_boxed_1037_ = lean_unbox(v_allowSynthFailures_1030_);
{
struct lean_results_1 _res = l_Lean_Meta_postprocessAppMVars(v_tacticName_1025_, v_mvarId_1026_, v_newMVars_1027_, v_binderInfos_1028_, v_synthAssignedInstances_boxed_1036_, v_allowSynthFailures_boxed_1037_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v_a_1034_);
lean_dec_ref(v_a_1033_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec_ref(v_newMVars_1027_);
return v_res_1038_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0(lean_object* v_mvar_1039_, lean_object* v_mvarId_1040_){
_start:
{
lean_object* v___x_1041_; uint8_t v___x_1042_; 
v___x_1041_ = l_Lean_Expr_mvarId_x21(v_mvar_1039_);
v___x_1042_ = l_Lean_instBEqMVarId_beq(v_mvarId_1040_, v___x_1041_);
lean_dec(v___x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0___boxed(lean_object* v_mvar_1043_, lean_object* v_mvarId_1044_){
_start:
{
uint8_t v_res_1045_; lean_object* v_r_1046_; 
v_res_1045_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0(v_mvar_1043_, v_mvarId_1044_);
lean_dec(v_mvarId_1044_);
lean_dec_ref(v_mvar_1043_);
v_r_1046_ = lean_box(v_res_1045_);
return v_r_1046_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0(lean_object* v_mvar_1047_, lean_object* v_as_1048_, size_t v_i_1049_, size_t v_stop_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_){
_start:
{
uint8_t v___x_1061_; 
v___x_1061_ = lean_usize_dec_eq(v_i_1049_, v_stop_1050_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1062_ = lean_array_uget_borrowed(v_as_1048_, v_i_1049_);
v___x_1063_ = lean_expr_eqv(v_mvar_1047_, v___x_1062_);
if (v___x_1063_ == 0)
{
lean_object* v___f_1064_; uint8_t v___x_1065_; lean_object* v___x_1066_; 
lean_inc_ref(v_mvar_1047_);
v___f_1064_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1064_, 0, v_mvar_1047_);
v___x_1065_ = 1;
lean_inc(v___x_1062_);
v___x_1066_ = lean_infer_type(v___x_1062_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
if (lean_ptr_tag(v___x_1066_) == 0)
{
lean_object* v_a_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; 
v_a_1067_ = lean_ctor_get(v___x_1066_, 0);
lean_inc(v_a_1067_);
lean_dec_ref_known(v___x_1066_, 1);
v___x_1068_ = lean_box(0);
v___x_1069_ = l_Lean_FindMVar_main(v___f_1064_, v_a_1067_, v___x_1068_);
if (!lean_is_scalar(v___x_1069_))
{
uint8_t v_tag_1070_; lean_object* v___x_1071_; 
lean_dec_ref_known(v___x_1069_, 1);
lean_dec_ref(v_mvar_1047_);
v_tag_1070_ = 0;
v___x_1071_ = lean_box(v___x_1065_);
struct lean_results_1 _res = {v___x_1071_, v_tag_1070_};
return _res;
}
else
{
goto v___jp_1056_;
}
}
else
{
lean_object* v_a_1072_; uint8_t v_tag_1073_; 
lean_dec_ref(v___f_1064_);
lean_dec_ref(v_mvar_1047_);
v_a_1072_ = lean_ctor_get(v___x_1066_, 0);
lean_inc(v_a_1072_);
lean_dec_ref_known(v___x_1066_, 1);
v_tag_1073_ = 1;
struct lean_results_1 _res = {v_a_1072_, v_tag_1073_};
return _res;
}
}
else
{
goto v___jp_1056_;
}
}
else
{
uint8_t v___x_1074_; uint8_t v_tag_1075_; lean_object* v___x_1076_; 
lean_dec_ref(v_mvar_1047_);
v___x_1074_ = 0;
v_tag_1075_ = 0;
v___x_1076_ = lean_box(v___x_1074_);
struct lean_results_1 _res = {v___x_1076_, v_tag_1075_};
return _res;
}
v___jp_1056_:
{
size_t v___x_1057_; size_t v___x_1058_; 
v___x_1057_ = ((size_t)1ULL);
v___x_1058_ = lean_usize_add(v_i_1049_, v___x_1057_);
v_i_1049_ = v___x_1058_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0___boxed(lean_object* v_mvar_1077_, lean_object* v_as_1078_, lean_object* v_i_1079_, lean_object* v_stop_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
size_t v_i_boxed_1086_; size_t v_stop_boxed_1087_; lean_object* v_res_1088_; 
v_i_boxed_1086_ = lean_unbox_usize(v_i_1079_);
lean_dec(v_i_1079_);
v_stop_boxed_1087_ = lean_unbox_usize(v_stop_1080_);
lean_dec(v_stop_1080_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0(v_mvar_1077_, v_as_1078_, v_i_boxed_1086_, v_stop_boxed_1087_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v_res_1088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1088_, 0, _res.v0);
}
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec_ref(v_as_1078_);
return v_res_1088_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers(lean_object* v_mvar_1089_, lean_object* v_otherMVars_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1096_ = lean_unsigned_to_nat(0u);
v___x_1097_ = lean_array_get_size(v_otherMVars_1090_);
v___x_1098_ = lean_nat_dec_lt(v___x_1096_, v___x_1097_);
if (v___x_1098_ == 0)
{
uint8_t v_tag_1099_; lean_object* v___x_1100_; 
lean_dec_ref(v_mvar_1089_);
v_tag_1099_ = 0;
v___x_1100_ = lean_box(v___x_1098_);
struct lean_results_1 _res = {v___x_1100_, v_tag_1099_};
return _res;
}
else
{
if (v___x_1098_ == 0)
{
uint8_t v_tag_1101_; lean_object* v___x_1102_; 
lean_dec_ref(v_mvar_1089_);
v_tag_1101_ = 0;
v___x_1102_ = lean_box(v___x_1098_);
struct lean_results_1 _res = {v___x_1102_, v_tag_1101_};
return _res;
}
else
{
size_t v___x_1103_; size_t v___x_1104_; 
v___x_1103_ = ((size_t)0ULL);
v___x_1104_ = lean_usize_of_nat(v___x_1097_);
return l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers_spec__0(v_mvar_1089_, v_otherMVars_1090_, v___x_1103_, v___x_1104_, v_a_1091_, v_a_1092_, v_a_1093_, v_a_1094_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers___boxed(lean_object* v_mvar_1107_, lean_object* v_otherMVars_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers(v_mvar_1107_, v_otherMVars_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v_a_1112_);
lean_dec_ref(v_a_1111_);
lean_dec(v_a_1110_);
lean_dec_ref(v_a_1109_);
lean_dec_ref(v_otherMVars_1108_);
return v_res_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0(lean_object* v_mvars_1115_, lean_object* v_as_1116_, size_t v_i_1117_, size_t v_stop_1118_, lean_object* v_b_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_a_1126_; uint8_t v___x_1131_; 
v___x_1131_ = lean_usize_dec_eq(v_i_1117_, v_stop_1118_);
if (v___x_1131_ == 0)
{
lean_object* v_fst_1132_; lean_object* v_snd_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1151_; 
v_fst_1132_ = lean_ctor_get(v_b_1119_, 0);
v_snd_1133_ = lean_ctor_get(v_b_1119_, 1);
v_isSharedCheck_1151_ = !lean_is_exclusive(v_b_1119_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1135_ = v_b_1119_;
v_isShared_1136_ = v_isSharedCheck_1151_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_snd_1133_);
lean_inc(v_fst_1132_);
lean_dec(v_b_1119_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1151_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1137_; lean_object* v_currMVarId_1138_; lean_object* v___y_1139_; uint8_t v___y_1140_; 
v___x_1137_ = lean_array_uget_borrowed(v_as_1116_, v_i_1117_);
v_currMVarId_1138_ = l_Lean_Expr_mvarId_x21(v___x_1137_);
lean_inc(v___x_1137_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_dependsOnOthers(v___x_1137_, v_mvars_1115_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v___y_1139_ = _res.v0;
v___y_1140_ = _res.v1;
}
if (v___y_1140_ == 0)
{
uint8_t v___x_1141_; 
v___x_1141_ = lean_unbox(v___y_1139_);
lean_dec(v___y_1139_);
if (v___x_1141_ == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1144_; 
v___x_1142_ = lean_array_push(v_fst_1132_, v_currMVarId_1138_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 0, v___x_1142_);
v___x_1144_ = v___x_1135_;
goto v_reusejp_1143_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1142_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_snd_1133_);
v___x_1144_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1143_;
}
v_reusejp_1143_:
{
v_a_1126_ = v___x_1144_;
goto v___jp_1125_;
}
}
else
{
lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1146_ = lean_array_push(v_snd_1133_, v_currMVarId_1138_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___x_1146_);
v___x_1148_ = v___x_1135_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1149_; 
v_reuseFailAlloc_1149_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1149_, 0, v_fst_1132_);
lean_ctor_set(v_reuseFailAlloc_1149_, 1, v___x_1146_);
v___x_1148_ = v_reuseFailAlloc_1149_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
v_a_1126_ = v___x_1148_;
goto v___jp_1125_;
}
}
}
else
{
uint8_t v_tag_1150_; 
lean_dec(v_currMVarId_1138_);
lean_del_object(v___x_1135_);
lean_dec(v_snd_1133_);
lean_dec(v_fst_1132_);
v_tag_1150_ = 1;
struct lean_results_1 _res = {v___y_1139_, v_tag_1150_};
return _res;
}
}
}
else
{
uint8_t v_tag_1152_; 
v_tag_1152_ = 0;
struct lean_results_1 _res = {v_b_1119_, v_tag_1152_};
return _res;
}
v___jp_1125_:
{
size_t v___x_1127_; size_t v___x_1128_; 
v___x_1127_ = ((size_t)1ULL);
v___x_1128_ = lean_usize_add(v_i_1117_, v___x_1127_);
v_i_1117_ = v___x_1128_;
v_b_1119_ = v_a_1126_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0___boxed(lean_object* v_mvars_1153_, lean_object* v_as_1154_, lean_object* v_i_1155_, lean_object* v_stop_1156_, lean_object* v_b_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_){
_start:
{
size_t v_i_boxed_1163_; size_t v_stop_boxed_1164_; lean_object* v_res_1165_; 
v_i_boxed_1163_ = lean_unbox_usize(v_i_1155_);
lean_dec(v_i_1155_);
v_stop_boxed_1164_ = lean_unbox_usize(v_stop_1156_);
lean_dec(v_stop_1156_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0(v_mvars_1153_, v_as_1154_, v_i_boxed_1163_, v_stop_boxed_1164_, v_b_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_);
v_res_1165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1165_, 0, _res.v0);
}
lean_dec(v___y_1161_);
lean_dec_ref(v___y_1160_);
lean_dec(v___y_1159_);
lean_dec_ref(v___y_1158_);
lean_dec_ref(v_as_1154_);
lean_dec_ref(v_mvars_1153_);
return v_res_1165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars(lean_object* v_mvars_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; uint8_t v___x_1179_; 
v___x_1176_ = lean_unsigned_to_nat(0u);
v___x_1177_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__1));
v___x_1178_ = lean_array_get_size(v_mvars_1170_);
v___x_1179_ = lean_nat_dec_lt(v___x_1176_, v___x_1178_);
if (v___x_1179_ == 0)
{
uint8_t v_tag_1180_; 
v_tag_1180_ = 0;
struct lean_results_1 _res = {v___x_1177_, v_tag_1180_};
return _res;
}
else
{
size_t v___x_1181_; size_t v___x_1182_; 
v___x_1181_ = ((size_t)0ULL);
v___x_1182_ = lean_usize_of_nat(v___x_1178_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars_spec__0(v_mvars_1170_, v_mvars_1170_, v___x_1181_, v___x_1182_, v___x_1177_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___boxed(lean_object* v_mvars_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_){
_start:
{
lean_object* v_res_1191_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars(v_mvars_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v_a_1189_);
lean_dec_ref(v_a_1188_);
lean_dec(v_a_1187_);
lean_dec_ref(v_a_1186_);
lean_dec_ref(v_mvars_1185_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals_spec__0(lean_object* v_a_1192_, lean_object* v_a_1193_){
_start:
{
if (!lean_is_scalar(v_a_1192_))
{
lean_object* v_head_1195_; lean_object* v_tail_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1205_; 
v_head_1195_ = lean_ctor_get(v_a_1192_, 0);
v_tail_1196_ = lean_ctor_get(v_a_1192_, 1);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_a_1192_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1198_ = v_a_1192_;
v_isShared_1199_ = v_isSharedCheck_1205_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_tail_1196_);
lean_inc(v_head_1195_);
lean_dec(v_a_1192_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1205_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1202_; 
v___x_1200_ = l_Lean_Expr_mvarId_x21(v_head_1195_);
lean_dec(v_head_1195_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 1, v_a_1193_);
lean_ctor_set(v___x_1198_, 0, v___x_1200_);
v___x_1202_ = v___x_1198_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1200_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_a_1193_);
v___x_1202_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
v_a_1192_ = v_tail_1196_;
v_a_1193_ = v___x_1202_;
goto _start;
}
}
}
else
{
lean_object* v___x_1194_; 
v___x_1194_ = l_List_reverse___redArg(v_a_1193_);
return v___x_1194_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals(lean_object* v_mvars_1206_, uint8_t v_x_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_){
_start:
{
switch(v_x_1207_)
{
case 0:
{
lean_object* v___y_1213_; uint8_t v___y_1214_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars(v_mvars_1206_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
v___y_1213_ = _res.v0;
v___y_1214_ = _res.v1;
}
lean_dec_ref(v_mvars_1206_);
if (v___y_1214_ == 0)
{
lean_object* v_fst_1215_; lean_object* v_snd_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v_tag_1220_; 
v_fst_1215_ = lean_ctor_get(v___y_1213_, 0);
lean_inc(v_fst_1215_);
v_snd_1216_ = lean_ctor_get(v___y_1213_, 1);
lean_inc(v_snd_1216_);
lean_dec(v___y_1213_);
v___x_1217_ = lean_array_to_list(v_fst_1215_);
v___x_1218_ = lean_array_to_list(v_snd_1216_);
v___x_1219_ = l_List_appendTR___redArg(v___x_1217_, v___x_1218_);
v_tag_1220_ = 0;
struct lean_results_1 _res = {v___x_1219_, v_tag_1220_};
return _res;
}
else
{
uint8_t v_tag_1221_; 
v_tag_1221_ = 1;
struct lean_results_1 _res = {v___y_1213_, v_tag_1221_};
return _res;
}
}
case 1:
{
lean_object* v___y_1222_; uint8_t v___y_1223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars(v_mvars_1206_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_);
v___y_1222_ = _res.v0;
v___y_1223_ = _res.v1;
}
lean_dec_ref(v_mvars_1206_);
if (v___y_1223_ == 0)
{
lean_object* v_fst_1224_; lean_object* v___x_1225_; uint8_t v_tag_1226_; 
v_fst_1224_ = lean_ctor_get(v___y_1222_, 0);
lean_inc(v_fst_1224_);
lean_dec(v___y_1222_);
v___x_1225_ = lean_array_to_list(v_fst_1224_);
v_tag_1226_ = 0;
struct lean_results_1 _res = {v___x_1225_, v_tag_1226_};
return _res;
}
else
{
uint8_t v_tag_1227_; 
v_tag_1227_ = 1;
struct lean_results_1 _res = {v___y_1222_, v_tag_1227_};
return _res;
}
}
case 2:
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; uint8_t v_tag_1231_; 
v___x_1228_ = lean_array_to_list(v_mvars_1206_);
v___x_1229_ = lean_box(0);
v___x_1230_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals_spec__0(v___x_1228_, v___x_1229_);
v_tag_1231_ = 0;
struct lean_results_1 _res = {v___x_1230_, v_tag_1231_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals___boxed(lean_object* v_mvars_1232_, lean_object* v_x_1233_, lean_object* v_a_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_){
_start:
{
uint8_t v_x_488__boxed_1239_; lean_object* v_res_1240_; 
v_x_488__boxed_1239_ = lean_unbox(v_x_1233_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals(v_mvars_1232_, v_x_488__boxed_1239_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
v_res_1240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1240_, 0, _res.v0);
}
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec_ref(v_a_1234_);
return v_res_1240_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply(uint8_t v_approx_1241_, lean_object* v_a_1242_, lean_object* v_b_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_){
_start:
{
if (v_approx_1241_ == 0)
{
return l_Lean_Meta_isExprDefEqGuarded(v_a_1242_, v_b_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_);
}
else
{
lean_object* v___x_1251_; uint8_t v_constApprox_1252_; uint8_t v_isDefEqStuckEx_1253_; uint8_t v_unificationHints_1254_; uint8_t v_proofIrrelevance_1255_; uint8_t v_assignSyntheticOpaque_1256_; uint8_t v_offsetCnstrs_1257_; uint8_t v_transparency_1258_; uint8_t v_etaStruct_1259_; uint8_t v_univApprox_1260_; uint8_t v_iota_1261_; uint8_t v_beta_1262_; uint8_t v_proj_1263_; uint8_t v_zeta_1264_; uint8_t v_zetaDelta_1265_; uint8_t v_zetaUnused_1266_; uint8_t v_zetaHave_1267_; uint8_t v_canUnfoldPredicateConfig_1268_; uint8_t v_stringLitToCtor_1269_; lean_object* v___x_1271_; uint8_t v_isShared_1272_; uint8_t v_isSharedCheck_1291_; 
v___x_1251_ = l_Lean_Meta_Context_config(v_a_1244_);
v_constApprox_1252_ = lean_ctor_get_uint8(v___x_1251_, 3);
v_isDefEqStuckEx_1253_ = lean_ctor_get_uint8(v___x_1251_, 4);
v_unificationHints_1254_ = lean_ctor_get_uint8(v___x_1251_, 5);
v_proofIrrelevance_1255_ = lean_ctor_get_uint8(v___x_1251_, 6);
v_assignSyntheticOpaque_1256_ = lean_ctor_get_uint8(v___x_1251_, 7);
v_offsetCnstrs_1257_ = lean_ctor_get_uint8(v___x_1251_, 8);
v_transparency_1258_ = lean_ctor_get_uint8(v___x_1251_, 9);
v_etaStruct_1259_ = lean_ctor_get_uint8(v___x_1251_, 10);
v_univApprox_1260_ = lean_ctor_get_uint8(v___x_1251_, 11);
v_iota_1261_ = lean_ctor_get_uint8(v___x_1251_, 12);
v_beta_1262_ = lean_ctor_get_uint8(v___x_1251_, 13);
v_proj_1263_ = lean_ctor_get_uint8(v___x_1251_, 14);
v_zeta_1264_ = lean_ctor_get_uint8(v___x_1251_, 15);
v_zetaDelta_1265_ = lean_ctor_get_uint8(v___x_1251_, 16);
v_zetaUnused_1266_ = lean_ctor_get_uint8(v___x_1251_, 17);
v_zetaHave_1267_ = lean_ctor_get_uint8(v___x_1251_, 18);
v_canUnfoldPredicateConfig_1268_ = lean_ctor_get_uint8(v___x_1251_, 19);
v_stringLitToCtor_1269_ = lean_ctor_get_uint8(v___x_1251_, 20);
v_isSharedCheck_1291_ = !lean_is_exclusive(v___x_1251_);
if (v_isSharedCheck_1291_ == 0)
{
v___x_1271_ = v___x_1251_;
v_isShared_1272_ = v_isSharedCheck_1291_;
goto v_resetjp_1270_;
}
else
{
lean_dec(v___x_1251_);
v___x_1271_ = lean_box(0);
v_isShared_1272_ = v_isSharedCheck_1291_;
goto v_resetjp_1270_;
}
v_resetjp_1270_:
{
lean_object* v___x_1274_; 
if (v_isShared_1272_ == 0)
{
v___x_1274_ = v___x_1271_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 0, 21);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 3, v_constApprox_1252_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 4, v_isDefEqStuckEx_1253_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 5, v_unificationHints_1254_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 6, v_proofIrrelevance_1255_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 7, v_assignSyntheticOpaque_1256_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 8, v_offsetCnstrs_1257_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 9, v_transparency_1258_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 10, v_etaStruct_1259_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 11, v_univApprox_1260_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 12, v_iota_1261_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 13, v_beta_1262_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 14, v_proj_1263_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 15, v_zeta_1264_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 16, v_zetaDelta_1265_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 17, v_zetaUnused_1266_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 18, v_zetaHave_1267_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 19, v_canUnfoldPredicateConfig_1268_);
lean_ctor_set_uint8(v_reuseFailAlloc_1290_, 20, v_stringLitToCtor_1269_);
v___x_1274_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
uint8_t v_trackZetaDelta_1275_; lean_object* v_zetaDeltaSet_1276_; lean_object* v_lctx_1277_; lean_object* v_localInstances_1278_; lean_object* v_defEqCtx_x3f_1279_; lean_object* v_synthPendingDepth_1280_; lean_object* v_customCanUnfoldPredicate_x3f_1281_; uint8_t v_univApprox_1282_; uint8_t v_inTypeClassResolution_1283_; uint8_t v_cacheInferType_1284_; uint64_t v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___y_1288_; uint8_t v___y_1289_; 
lean_ctor_set_uint8(v___x_1274_, 0, v_approx_1241_);
lean_ctor_set_uint8(v___x_1274_, 1, v_approx_1241_);
lean_ctor_set_uint8(v___x_1274_, 2, v_approx_1241_);
v_trackZetaDelta_1275_ = lean_ctor_get_uint8(v_a_1244_, sizeof(void*)*7);
v_zetaDeltaSet_1276_ = lean_ctor_get(v_a_1244_, 1);
v_lctx_1277_ = lean_ctor_get(v_a_1244_, 2);
v_localInstances_1278_ = lean_ctor_get(v_a_1244_, 3);
v_defEqCtx_x3f_1279_ = lean_ctor_get(v_a_1244_, 4);
v_synthPendingDepth_1280_ = lean_ctor_get(v_a_1244_, 5);
v_customCanUnfoldPredicate_x3f_1281_ = lean_ctor_get(v_a_1244_, 6);
v_univApprox_1282_ = lean_ctor_get_uint8(v_a_1244_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1283_ = lean_ctor_get_uint8(v_a_1244_, sizeof(void*)*7 + 2);
v_cacheInferType_1284_ = lean_ctor_get_uint8(v_a_1244_, sizeof(void*)*7 + 3);
v___x_1285_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_1274_);
v___x_1286_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_1286_, 0, v___x_1274_);
lean_ctor_set_uint64(v___x_1286_, sizeof(void*)*1, v___x_1285_);
lean_inc(v_customCanUnfoldPredicate_x3f_1281_);
lean_inc(v_synthPendingDepth_1280_);
lean_inc(v_defEqCtx_x3f_1279_);
lean_inc_ref(v_localInstances_1278_);
lean_inc_ref(v_lctx_1277_);
lean_inc(v_zetaDeltaSet_1276_);
v___x_1287_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v_zetaDeltaSet_1276_);
lean_ctor_set(v___x_1287_, 2, v_lctx_1277_);
lean_ctor_set(v___x_1287_, 3, v_localInstances_1278_);
lean_ctor_set(v___x_1287_, 4, v_defEqCtx_x3f_1279_);
lean_ctor_set(v___x_1287_, 5, v_synthPendingDepth_1280_);
lean_ctor_set(v___x_1287_, 6, v_customCanUnfoldPredicate_x3f_1281_);
lean_ctor_set_uint8(v___x_1287_, sizeof(void*)*7, v_trackZetaDelta_1275_);
lean_ctor_set_uint8(v___x_1287_, sizeof(void*)*7 + 1, v_univApprox_1282_);
lean_ctor_set_uint8(v___x_1287_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1283_);
lean_ctor_set_uint8(v___x_1287_, sizeof(void*)*7 + 3, v_cacheInferType_1284_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_a_1242_, v_b_1243_, v___x_1287_, v_a_1245_, v_a_1246_, v_a_1247_);
v___y_1288_ = _res.v0;
v___y_1289_ = _res.v1;
}
lean_dec_ref_known(v___x_1287_, 7);
struct lean_results_1 _res = {v___y_1288_, v___y_1289_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply___boxed(lean_object* v_approx_1292_, lean_object* v_a_1293_, lean_object* v_b_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_){
_start:
{
uint8_t v_approx_boxed_1300_; lean_object* v_res_1301_; 
v_approx_boxed_1300_ = lean_unbox(v_approx_1292_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply(v_approx_boxed_1300_, v_a_1293_, v_b_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_);
v_res_1301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1301_, 0, _res.v0);
}
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
return v_res_1301_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go(lean_object* v_mvarId_1302_, lean_object* v_cfg_1303_, lean_object* v_term_x3f_1304_, lean_object* v_targetType_1305_, lean_object* v_eType_1306_, lean_object* v_rangeNumArgs_1307_, lean_object* v_i_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_conclusionType_x3f_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v_lower_1323_; lean_object* v_upper_1324_; uint8_t v___x_1325_; 
v_lower_1323_ = lean_ctor_get(v_rangeNumArgs_1307_, 0);
v_upper_1324_ = lean_ctor_get(v_rangeNumArgs_1307_, 1);
v___x_1325_ = lean_nat_dec_lt(v_i_1308_, v_upper_1324_);
if (v___x_1325_ == 0)
{
lean_object* v___x_1326_; uint8_t v___x_1327_; 
lean_dec(v_i_1308_);
v___x_1326_ = lean_unsigned_to_nat(0u);
v___x_1327_ = lean_nat_dec_eq(v_lower_1323_, v___x_1326_);
if (v___x_1327_ == 0)
{
lean_object* v___x_1328_; uint8_t v___x_1329_; lean_object* v___y_1330_; uint8_t v___y_1331_; 
lean_inc(v_lower_1323_);
v___x_1328_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1328_, 0, v_lower_1323_);
v___x_1329_ = 0;
lean_inc_ref(v_eType_1306_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_eType_1306_, v___x_1328_, v___x_1329_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
v___y_1330_ = _res.v0;
v___y_1331_ = _res.v1;
}
lean_dec_ref_known(v___x_1328_, 1);
if (v___y_1331_ == 0)
{
lean_object* v_snd_1332_; lean_object* v_snd_1333_; lean_object* v___x_1334_; 
v_snd_1332_ = lean_ctor_get(v___y_1330_, 1);
lean_inc(v_snd_1332_);
lean_dec(v___y_1330_);
v_snd_1333_ = lean_ctor_get(v_snd_1332_, 1);
lean_inc(v_snd_1333_);
lean_dec(v_snd_1332_);
v___x_1334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1334_, 0, v_snd_1333_);
v_conclusionType_x3f_1315_ = v___x_1334_;
v___y_1316_ = v_a_1309_;
v___y_1317_ = v_a_1310_;
v___y_1318_ = v_a_1311_;
v___y_1319_ = v_a_1312_;
goto v___jp_1314_;
}
else
{
uint8_t v_tag_1335_; 
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
v_tag_1335_ = 1;
struct lean_results_1 _res = {v___y_1330_, v_tag_1335_};
return _res;
}
}
else
{
lean_object* v___x_1336_; 
v___x_1336_ = lean_box(0);
v_conclusionType_x3f_1315_ = v___x_1336_;
v___y_1316_ = v_a_1309_;
v___y_1317_ = v_a_1310_;
v___y_1318_ = v_a_1311_;
v___y_1319_ = v_a_1312_;
goto v___jp_1314_;
}
}
else
{
lean_object* v___y_1337_; uint8_t v___y_1338_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_1310_, v_a_1312_);
v___y_1337_ = _res.v0;
v___y_1338_ = _res.v1;
}
if (v___y_1338_ == 0)
{
lean_object* v___x_1339_; uint8_t v___x_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; 
lean_inc(v_i_1308_);
v___x_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1339_, 0, v_i_1308_);
v___x_1340_ = 0;
lean_inc_ref(v_eType_1306_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescopeReducing(v_eType_1306_, v___x_1339_, v___x_1340_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
lean_dec_ref_known(v___x_1339_, 1);
if (v___y_1342_ == 0)
{
lean_object* v_snd_1343_; lean_object* v_fst_1344_; lean_object* v_fst_1345_; lean_object* v_snd_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1366_; 
v_snd_1343_ = lean_ctor_get(v___y_1341_, 1);
lean_inc(v_snd_1343_);
v_fst_1344_ = lean_ctor_get(v___y_1341_, 0);
lean_inc(v_fst_1344_);
lean_dec(v___y_1341_);
v_fst_1345_ = lean_ctor_get(v_snd_1343_, 0);
v_snd_1346_ = lean_ctor_get(v_snd_1343_, 1);
v_isSharedCheck_1366_ = !lean_is_exclusive(v_snd_1343_);
if (v_isSharedCheck_1366_ == 0)
{
v___x_1348_ = v_snd_1343_;
v_isShared_1349_ = v_isSharedCheck_1366_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_snd_1346_);
lean_inc(v_fst_1345_);
lean_dec(v_snd_1343_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1366_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
uint8_t v_approx_1350_; lean_object* v___y_1351_; uint8_t v___y_1352_; 
v_approx_1350_ = lean_ctor_get_uint8(v_cfg_1303_, 3);
lean_inc_ref(v_targetType_1305_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply(v_approx_1350_, v_snd_1346_, v_targetType_1305_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
uint8_t v___x_1353_; 
v___x_1353_ = lean_unbox(v___y_1351_);
lean_dec(v___y_1351_);
if (v___x_1353_ == 0)
{
lean_object* v___y_1354_; uint8_t v___y_1355_; 
lean_del_object(v___x_1348_);
lean_dec(v_fst_1345_);
lean_dec(v_fst_1344_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_1337_, v_a_1310_, v_a_1312_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
lean_dec(v___y_1354_);
v___x_1356_ = lean_unsigned_to_nat(1u);
v___x_1357_ = lean_nat_add(v_i_1308_, v___x_1356_);
lean_dec(v_i_1308_);
v_i_1308_ = v___x_1357_;
goto _start;
}
else
{
uint8_t v_tag_1360_; 
lean_dec(v_i_1308_);
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
v_tag_1360_ = 1;
struct lean_results_1 _res = {v___y_1354_, v_tag_1360_};
return _res;
}
}
else
{
lean_object* v___x_1362_; 
lean_dec(v___y_1337_);
lean_dec(v_i_1308_);
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
if (v_isShared_1349_ == 0)
{
lean_ctor_set(v___x_1348_, 1, v_fst_1345_);
lean_ctor_set(v___x_1348_, 0, v_fst_1344_);
v___x_1362_ = v___x_1348_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1364_; 
v_reuseFailAlloc_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1364_, 0, v_fst_1344_);
lean_ctor_set(v_reuseFailAlloc_1364_, 1, v_fst_1345_);
v___x_1362_ = v_reuseFailAlloc_1364_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
uint8_t v_tag_1363_; 
v_tag_1363_ = 0;
struct lean_results_1 _res = {v___x_1362_, v_tag_1363_};
return _res;
}
}
}
else
{
uint8_t v_tag_1365_; 
lean_del_object(v___x_1348_);
lean_dec(v_fst_1345_);
lean_dec(v_fst_1344_);
lean_dec(v___y_1337_);
lean_dec(v_i_1308_);
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
v_tag_1365_ = 1;
struct lean_results_1 _res = {v___y_1351_, v_tag_1365_};
return _res;
}
}
}
else
{
uint8_t v_tag_1367_; 
lean_dec(v___y_1337_);
lean_dec(v_i_1308_);
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
v_tag_1367_ = 1;
struct lean_results_1 _res = {v___y_1341_, v_tag_1367_};
return _res;
}
}
else
{
uint8_t v_tag_1368_; 
lean_dec(v_i_1308_);
lean_dec_ref(v_eType_1306_);
lean_dec_ref(v_targetType_1305_);
lean_dec(v_term_x3f_1304_);
lean_dec(v_mvarId_1302_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1337_, v_tag_1368_};
return _res;
}
}
v___jp_1314_:
{
uint8_t v_approx_1320_; 
v_approx_1320_ = lean_ctor_get_uint8(v_cfg_1303_, 3);
return l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg(v_mvarId_1302_, v_eType_1306_, v_conclusionType_x3f_1315_, v_targetType_1305_, v_term_x3f_1304_, v_approx_1320_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go___boxed(lean_object* v_mvarId_1369_, lean_object* v_cfg_1370_, lean_object* v_term_x3f_1371_, lean_object* v_targetType_1372_, lean_object* v_eType_1373_, lean_object* v_rangeNumArgs_1374_, lean_object* v_i_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_){
_start:
{
lean_object* v_res_1381_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go(v_mvarId_1369_, v_cfg_1370_, v_term_x3f_1371_, v_targetType_1372_, v_eType_1373_, v_rangeNumArgs_1374_, v_i_1375_, v_a_1376_, v_a_1377_, v_a_1378_, v_a_1379_);
v_res_1381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1381_, 0, _res.v0);
}
lean_dec(v_a_1379_);
lean_dec_ref(v_a_1378_);
lean_dec(v_a_1377_);
lean_dec_ref(v_a_1376_);
lean_dec_ref(v_rangeNumArgs_1374_);
lean_dec_ref(v_cfg_1370_);
return v_res_1381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(lean_object* v_e_1382_, lean_object* v___y_1383_){
_start:
{
uint8_t v___x_1385_; 
v___x_1385_ = l_Lean_Expr_hasMVar(v_e_1382_);
if (v___x_1385_ == 0)
{
uint8_t v_tag_1386_; 
v_tag_1386_ = 0;
struct lean_results_1 _res = {v_e_1382_, v_tag_1386_};
return _res;
}
else
{
lean_object* v___x_1387_; lean_object* v_mctx_1388_; lean_object* v___x_1389_; lean_object* v_fst_1390_; lean_object* v_snd_1391_; lean_object* v___x_1392_; lean_object* v_cache_1393_; lean_object* v_zetaDeltaFVarIds_1394_; lean_object* v_postponed_1395_; lean_object* v_diag_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1405_; 
v___x_1387_ = lean_st_ref_get(v___y_1383_);
v_mctx_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc_ref(v_mctx_1388_);
lean_dec(v___x_1387_);
v___x_1389_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1382_, v_mctx_1388_);
v_fst_1390_ = lean_ctor_get(v___x_1389_, 0);
lean_inc(v_fst_1390_);
v_snd_1391_ = lean_ctor_get(v___x_1389_, 1);
lean_inc(v_snd_1391_);
lean_dec_ref(v___x_1389_);
v___x_1392_ = lean_st_ref_take(v___y_1383_);
v_cache_1393_ = lean_ctor_get(v___x_1392_, 1);
v_zetaDeltaFVarIds_1394_ = lean_ctor_get(v___x_1392_, 2);
v_postponed_1395_ = lean_ctor_get(v___x_1392_, 3);
v_diag_1396_ = lean_ctor_get(v___x_1392_, 4);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1392_);
if (v_isSharedCheck_1405_ == 0)
{
lean_object* v_unused_1406_; 
v_unused_1406_ = lean_ctor_get(v___x_1392_, 0);
lean_dec(v_unused_1406_);
v___x_1398_ = v___x_1392_;
v_isShared_1399_ = v_isSharedCheck_1405_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_diag_1396_);
lean_inc(v_postponed_1395_);
lean_inc(v_zetaDeltaFVarIds_1394_);
lean_inc(v_cache_1393_);
lean_dec(v___x_1392_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1405_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1401_; 
if (v_isShared_1399_ == 0)
{
lean_ctor_set(v___x_1398_, 0, v_snd_1391_);
v___x_1401_ = v___x_1398_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_snd_1391_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v_cache_1393_);
lean_ctor_set(v_reuseFailAlloc_1404_, 2, v_zetaDeltaFVarIds_1394_);
lean_ctor_set(v_reuseFailAlloc_1404_, 3, v_postponed_1395_);
lean_ctor_set(v_reuseFailAlloc_1404_, 4, v_diag_1396_);
v___x_1401_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; uint8_t v_tag_1403_; 
v___x_1402_ = lean_st_ref_put(v___y_1383_, v___x_1401_);
v_tag_1403_ = 0;
struct lean_results_1 _res = {v_fst_1390_, v_tag_1403_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg___boxed(lean_object* v_e_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
lean_object* v_res_1410_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(v_e_1407_, v___y_1408_);
v_res_1410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1410_, 0, _res.v0);
}
lean_dec(v___y_1408_);
return v_res_1410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0(lean_object* v_e_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(v_e_1411_, v___y_1413_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___boxed(lean_object* v_e_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v_res_1425_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0(v_e_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
return v_res_1425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(lean_object* v_mvarId_1426_, lean_object* v_x_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
lean_object* v___y_1433_; uint8_t v___y_1434_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1426_, v_x_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
v___y_1433_ = _res.v0;
v___y_1434_ = _res.v1;
}
if (v___y_1434_ == 0)
{
uint8_t v_tag_1435_; 
v_tag_1435_ = 0;
struct lean_results_1 _res = {v___y_1433_, v_tag_1435_};
return _res;
}
else
{
uint8_t v_tag_1436_; 
v_tag_1436_ = 1;
struct lean_results_1 _res = {v___y_1433_, v_tag_1436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg___boxed(lean_object* v_mvarId_1437_, lean_object* v_x_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_){
_start:
{
lean_object* v_res_1444_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_1437_, v_x_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v_res_1444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1444_, 0, _res.v0);
}
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
return v_res_1444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6(lean_object* v_00_u03b1_1445_, lean_object* v_mvarId_1446_, lean_object* v_x_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_1446_, v_x_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___boxed(lean_object* v_00_u03b1_1455_, lean_object* v_mvarId_1456_, lean_object* v_x_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_){
_start:
{
lean_object* v_res_1463_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6(v_00_u03b1_1455_, v_mvarId_1456_, v_x_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg(lean_object* v_as_1464_, size_t v_i_1465_, size_t v_stop_1466_, lean_object* v_b_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v_a_1471_; uint8_t v___x_1476_; 
v___x_1476_ = lean_usize_dec_eq(v_i_1465_, v_stop_1466_);
if (v___x_1476_ == 0)
{
lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___y_1479_; uint8_t v___y_1480_; 
v___x_1477_ = lean_array_uget_borrowed(v_as_1464_, v_i_1465_);
v___x_1478_ = l_Lean_Expr_mvarId_x21(v___x_1477_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_synthAppInstances_spec__0___redArg(v___x_1478_, v___y_1468_);
v___y_1479_ = _res.v0;
v___y_1480_ = _res.v1;
}
lean_dec(v___x_1478_);
if (v___y_1480_ == 0)
{
uint8_t v___x_1481_; 
v___x_1481_ = lean_unbox(v___y_1479_);
lean_dec(v___y_1479_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; 
lean_inc(v___x_1477_);
v___x_1482_ = lean_array_push(v_b_1467_, v___x_1477_);
v_a_1471_ = v___x_1482_;
goto v___jp_1470_;
}
else
{
v_a_1471_ = v_b_1467_;
goto v___jp_1470_;
}
}
else
{
uint8_t v_tag_1483_; 
lean_dec_ref(v_b_1467_);
v_tag_1483_ = 1;
struct lean_results_1 _res = {v___y_1479_, v_tag_1483_};
return _res;
}
}
else
{
uint8_t v_tag_1484_; 
v_tag_1484_ = 0;
struct lean_results_1 _res = {v_b_1467_, v_tag_1484_};
return _res;
}
v___jp_1470_:
{
size_t v___x_1472_; size_t v___x_1473_; 
v___x_1472_ = ((size_t)1ULL);
v___x_1473_ = lean_usize_add(v_i_1465_, v___x_1472_);
v_i_1465_ = v___x_1473_;
v_b_1467_ = v_a_1471_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg___boxed(lean_object* v_as_1485_, lean_object* v_i_1486_, lean_object* v_stop_1487_, lean_object* v_b_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_){
_start:
{
size_t v_i_boxed_1491_; size_t v_stop_boxed_1492_; lean_object* v_res_1493_; 
v_i_boxed_1491_ = lean_unbox_usize(v_i_1486_);
lean_dec(v_i_1486_);
v_stop_boxed_1492_ = lean_unbox_usize(v_stop_1487_);
lean_dec(v_stop_1487_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg(v_as_1485_, v_i_boxed_1491_, v_stop_boxed_1492_, v_b_1488_, v___y_1489_);
v_res_1493_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1493_, 0, _res.v0);
}
lean_dec(v___y_1489_);
lean_dec_ref(v_as_1485_);
return v_res_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_MVarId_apply_spec__3(lean_object* v_as_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
if (!lean_is_scalar(v_as_1494_))
{
lean_object* v_head_1502_; lean_object* v_tail_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_head_1502_ = lean_ctor_get(v_as_1494_, 0);
lean_inc(v_head_1502_);
v_tail_1503_ = lean_ctor_get(v_as_1494_, 1);
lean_inc(v_tail_1503_);
lean_dec_ref_known(v_as_1494_, 2);
{
struct lean_results_1 _res = l_Lean_MVarId_headBetaType(v_head_1502_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
lean_dec(v___y_1504_);
v_as_1494_ = v_tail_1503_;
goto _start;
}
else
{
lean_dec(v_tail_1503_);
struct lean_results_1 _res = {v___y_1504_, v___y_1505_};
return _res;
}
}
else
{
lean_object* v___x_1500_; uint8_t v_tag_1501_; 
v___x_1500_ = lean_box(0);
v_tag_1501_ = 0;
struct lean_results_1 _res = {v___x_1500_, v_tag_1501_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_MVarId_apply_spec__3___boxed(lean_object* v_as_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_){
_start:
{
lean_object* v_res_1514_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_MVarId_apply_spec__3(v_as_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_);
v_res_1514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1514_, 0, _res.v0);
}
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec(v___y_1510_);
lean_dec_ref(v___y_1509_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9___redArg(lean_object* v_x_1515_, lean_object* v_x_1516_, lean_object* v_x_1517_, lean_object* v_x_1518_){
_start:
{
lean_object* v_ks_1519_; lean_object* v_vs_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1544_; 
v_ks_1519_ = lean_ctor_get(v_x_1515_, 0);
v_vs_1520_ = lean_ctor_get(v_x_1515_, 1);
v_isSharedCheck_1544_ = !lean_is_exclusive(v_x_1515_);
if (v_isSharedCheck_1544_ == 0)
{
v___x_1522_ = v_x_1515_;
v_isShared_1523_ = v_isSharedCheck_1544_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_vs_1520_);
lean_inc(v_ks_1519_);
lean_dec(v_x_1515_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1544_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; uint8_t v___x_1525_; 
v___x_1524_ = lean_array_get_size(v_ks_1519_);
v___x_1525_ = lean_nat_dec_lt(v_x_1516_, v___x_1524_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1529_; 
lean_dec(v_x_1516_);
v___x_1526_ = lean_array_push(v_ks_1519_, v_x_1517_);
v___x_1527_ = lean_array_push(v_vs_1520_, v_x_1518_);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 1, v___x_1527_);
lean_ctor_set(v___x_1522_, 0, v___x_1526_);
v___x_1529_ = v___x_1522_;
goto v_reusejp_1528_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v___x_1527_);
v___x_1529_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1528_;
}
v_reusejp_1528_:
{
return v___x_1529_;
}
}
else
{
lean_object* v_k_x27_1531_; uint8_t v___x_1532_; 
v_k_x27_1531_ = lean_array_fget_borrowed(v_ks_1519_, v_x_1516_);
v___x_1532_ = l_Lean_instBEqMVarId_beq(v_x_1517_, v_k_x27_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1534_; 
if (v_isShared_1523_ == 0)
{
v___x_1534_ = v___x_1522_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1538_; 
v_reuseFailAlloc_1538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1538_, 0, v_ks_1519_);
lean_ctor_set(v_reuseFailAlloc_1538_, 1, v_vs_1520_);
v___x_1534_ = v_reuseFailAlloc_1538_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; 
v___x_1535_ = lean_unsigned_to_nat(1u);
v___x_1536_ = lean_nat_add(v_x_1516_, v___x_1535_);
lean_dec(v_x_1516_);
v_x_1515_ = v___x_1534_;
v_x_1516_ = v___x_1536_;
goto _start;
}
}
else
{
lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1542_; 
v___x_1539_ = lean_array_fset(v_ks_1519_, v_x_1516_, v_x_1517_);
v___x_1540_ = lean_array_fset(v_vs_1520_, v_x_1516_, v_x_1518_);
lean_dec(v_x_1516_);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 1, v___x_1540_);
lean_ctor_set(v___x_1522_, 0, v___x_1539_);
v___x_1542_ = v___x_1522_;
goto v_reusejp_1541_;
}
else
{
lean_object* v_reuseFailAlloc_1543_; 
v_reuseFailAlloc_1543_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1543_, 0, v___x_1539_);
lean_ctor_set(v_reuseFailAlloc_1543_, 1, v___x_1540_);
v___x_1542_ = v_reuseFailAlloc_1543_;
goto v_reusejp_1541_;
}
v_reusejp_1541_:
{
return v___x_1542_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8___redArg(lean_object* v_n_1545_, lean_object* v_k_1546_, lean_object* v_v_1547_){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
v___x_1548_ = lean_unsigned_to_nat(0u);
v___x_1549_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9___redArg(v_n_1545_, v___x_1548_, v_k_1546_, v_v_1547_);
return v___x_1549_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1550_; 
v___x_1550_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(lean_object* v_x_1551_, size_t v_x_1552_, size_t v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_){
_start:
{
if (lean_ptr_tag(v_x_1551_) == 0)
{
lean_object* v_es_1556_; size_t v___x_1557_; size_t v___x_1558_; lean_object* v_j_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v_es_1556_ = lean_ctor_get(v_x_1551_, 0);
v___x_1557_ = ((size_t)31ULL);
v___x_1558_ = lean_usize_land(v_x_1552_, v___x_1557_);
v_j_1559_ = lean_usize_to_nat(v___x_1558_);
v___x_1560_ = lean_array_get_size(v_es_1556_);
v___x_1561_ = lean_nat_dec_lt(v_j_1559_, v___x_1560_);
if (v___x_1561_ == 0)
{
lean_dec(v_j_1559_);
lean_dec(v_x_1555_);
lean_dec(v_x_1554_);
return v_x_1551_;
}
else
{
lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1601_; 
lean_inc_ref(v_es_1556_);
v_isSharedCheck_1601_ = !lean_is_exclusive(v_x_1551_);
if (v_isSharedCheck_1601_ == 0)
{
lean_object* v_unused_1602_; 
v_unused_1602_ = lean_ctor_get(v_x_1551_, 0);
lean_dec(v_unused_1602_);
v___x_1563_ = v_x_1551_;
v_isShared_1564_ = v_isSharedCheck_1601_;
goto v_resetjp_1562_;
}
else
{
lean_dec(v_x_1551_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1601_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v_xs_1565_; lean_object* v_v_1566_; lean_object* v___x_1567_; lean_object* v_xs_x27_1568_; lean_object* v___y_1570_; 
v_xs_1565_ = lean_ensure_exclusive_array(v_es_1556_);
v_v_1566_ = lean_array_fget_borrowed(v_xs_1565_, v_j_1559_);
v___x_1567_ = lean_box(0);
v_xs_x27_1568_ = lean_array_fset_exclusive_no_dec(v_xs_1565_, v_j_1559_, v___x_1567_);
switch(lean_obj_tag(v_v_1566_))
{
case 0:
{
lean_object* v_key_1575_; lean_object* v_val_1576_; lean_object* v___x_1578_; uint8_t v_isShared_1579_; uint8_t v_isSharedCheck_1586_; 
v_key_1575_ = lean_ctor_get(v_v_1566_, 0);
v_val_1576_ = lean_ctor_get(v_v_1566_, 1);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_v_1566_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1578_ = v_v_1566_;
v_isShared_1579_ = v_isSharedCheck_1586_;
goto v_resetjp_1577_;
}
else
{
lean_inc(v_val_1576_);
lean_inc(v_key_1575_);
lean_dec(v_v_1566_);
v___x_1578_ = lean_box(0);
v_isShared_1579_ = v_isSharedCheck_1586_;
goto v_resetjp_1577_;
}
v_resetjp_1577_:
{
uint8_t v___x_1580_; 
v___x_1580_ = l_Lean_instBEqMVarId_beq(v_x_1554_, v_key_1575_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
lean_del_object(v___x_1578_);
v___x_1581_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1575_, v_val_1576_, v_x_1554_, v_x_1555_);
v___x_1582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1581_);
v___y_1570_ = v___x_1582_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1584_; 
lean_dec(v_val_1576_);
lean_dec(v_key_1575_);
if (v_isShared_1579_ == 0)
{
lean_ctor_set(v___x_1578_, 1, v_x_1555_);
lean_ctor_set(v___x_1578_, 0, v_x_1554_);
v___x_1584_ = v___x_1578_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_x_1554_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_x_1555_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
v___y_1570_ = v___x_1584_;
goto v___jp_1569_;
}
}
}
}
case 1:
{
lean_object* v_node_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1599_; 
v_node_1587_ = lean_ctor_get(v_v_1566_, 0);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_v_1566_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1589_ = v_v_1566_;
v_isShared_1590_ = v_isSharedCheck_1599_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_node_1587_);
lean_dec(v_v_1566_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1599_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; size_t v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1597_; 
v___x_1591_ = ((size_t)5ULL);
v___x_1592_ = lean_usize_shift_right(v_x_1552_, v___x_1591_);
v___x_1593_ = ((size_t)1ULL);
v___x_1594_ = lean_usize_add(v_x_1553_, v___x_1593_);
v___x_1595_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(v_node_1587_, v___x_1592_, v___x_1594_, v_x_1554_, v_x_1555_);
if (v_isShared_1590_ == 0)
{
lean_ctor_set(v___x_1589_, 0, v___x_1595_);
v___x_1597_ = v___x_1589_;
goto v_reusejp_1596_;
}
else
{
lean_object* v_reuseFailAlloc_1598_; 
v_reuseFailAlloc_1598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1598_, 0, v___x_1595_);
v___x_1597_ = v_reuseFailAlloc_1598_;
goto v_reusejp_1596_;
}
v_reusejp_1596_:
{
v___y_1570_ = v___x_1597_;
goto v___jp_1569_;
}
}
}
case 2:
{
lean_object* v___x_1600_; 
v___x_1600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1600_, 0, v_x_1554_);
lean_ctor_set(v___x_1600_, 1, v_x_1555_);
v___y_1570_ = v___x_1600_;
goto v___jp_1569_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1569_:
{
lean_object* v___x_1571_; lean_object* v___x_1573_; 
v___x_1571_ = lean_array_fset(v_xs_x27_1568_, v_j_1559_, v___y_1570_);
lean_dec(v_j_1559_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 0, v___x_1571_);
v___x_1573_ = v___x_1563_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1571_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
}
}
}
else
{
lean_object* v_ks_1603_; lean_object* v_vs_1604_; lean_object* v___x_1606_; uint8_t v_isShared_1607_; uint8_t v_isSharedCheck_1622_; 
v_ks_1603_ = lean_ctor_get(v_x_1551_, 0);
v_vs_1604_ = lean_ctor_get(v_x_1551_, 1);
v_isSharedCheck_1622_ = !lean_is_exclusive(v_x_1551_);
if (v_isSharedCheck_1622_ == 0)
{
v___x_1606_ = v_x_1551_;
v_isShared_1607_ = v_isSharedCheck_1622_;
goto v_resetjp_1605_;
}
else
{
lean_inc(v_vs_1604_);
lean_inc(v_ks_1603_);
lean_dec(v_x_1551_);
v___x_1606_ = lean_box(0);
v_isShared_1607_ = v_isSharedCheck_1622_;
goto v_resetjp_1605_;
}
v_resetjp_1605_:
{
lean_object* v___x_1609_; 
if (v_isShared_1607_ == 0)
{
v___x_1609_ = v___x_1606_;
goto v_reusejp_1608_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v_ks_1603_);
lean_ctor_set(v_reuseFailAlloc_1621_, 1, v_vs_1604_);
v___x_1609_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1608_;
}
v_reusejp_1608_:
{
lean_object* v_newNode_1610_; size_t v___x_1611_; uint8_t v___x_1612_; 
v_newNode_1610_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8___redArg(v___x_1609_, v_x_1554_, v_x_1555_);
v___x_1611_ = ((size_t)7ULL);
v___x_1612_ = lean_usize_dec_le(v___x_1611_, v_x_1553_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; lean_object* v___x_1614_; uint8_t v___x_1615_; 
v___x_1613_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1610_);
v___x_1614_ = lean_unsigned_to_nat(4u);
v___x_1615_ = lean_nat_dec_lt(v___x_1613_, v___x_1614_);
lean_dec(v___x_1613_);
if (v___x_1615_ == 0)
{
lean_object* v_ks_1616_; lean_object* v_vs_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; 
v_ks_1616_ = lean_ctor_get(v_newNode_1610_, 0);
lean_inc_ref(v_ks_1616_);
v_vs_1617_ = lean_ctor_get(v_newNode_1610_, 1);
lean_inc_ref(v_vs_1617_);
lean_dec_ref(v_newNode_1610_);
v___x_1618_ = lean_unsigned_to_nat(0u);
v___x_1619_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___closed__0);
v___x_1620_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg(v_x_1553_, v_ks_1616_, v_vs_1617_, v___x_1618_, v___x_1619_);
lean_dec_ref(v_vs_1617_);
lean_dec_ref(v_ks_1616_);
return v___x_1620_;
}
else
{
return v_newNode_1610_;
}
}
else
{
return v_newNode_1610_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg(size_t v_depth_1623_, lean_object* v_keys_1624_, lean_object* v_vals_1625_, lean_object* v_i_1626_, lean_object* v_entries_1627_){
_start:
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = lean_array_get_size(v_keys_1624_);
v___x_1629_ = lean_nat_dec_lt(v_i_1626_, v___x_1628_);
if (v___x_1629_ == 0)
{
lean_dec(v_i_1626_);
return v_entries_1627_;
}
else
{
lean_object* v_k_1630_; lean_object* v_v_1631_; uint64_t v___x_1632_; size_t v_h_1633_; size_t v___x_1634_; lean_object* v___x_1635_; size_t v___x_1636_; size_t v___x_1637_; size_t v___x_1638_; size_t v_h_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; 
v_k_1630_ = lean_array_fget_borrowed(v_keys_1624_, v_i_1626_);
v_v_1631_ = lean_array_fget_borrowed(v_vals_1625_, v_i_1626_);
v___x_1632_ = l_Lean_instHashableMVarId_hash(v_k_1630_);
v_h_1633_ = lean_uint64_to_usize(v___x_1632_);
v___x_1634_ = ((size_t)5ULL);
v___x_1635_ = lean_unsigned_to_nat(1u);
v___x_1636_ = ((size_t)1ULL);
v___x_1637_ = lean_usize_sub(v_depth_1623_, v___x_1636_);
v___x_1638_ = lean_usize_mul(v___x_1634_, v___x_1637_);
v_h_1639_ = lean_usize_shift_right(v_h_1633_, v___x_1638_);
v___x_1640_ = lean_nat_add(v_i_1626_, v___x_1635_);
lean_dec(v_i_1626_);
lean_inc(v_v_1631_);
lean_inc(v_k_1630_);
v___x_1641_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(v_entries_1627_, v_h_1639_, v_depth_1623_, v_k_1630_, v_v_1631_);
v_i_1626_ = v___x_1640_;
v_entries_1627_ = v___x_1641_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg___boxed(lean_object* v_depth_1643_, lean_object* v_keys_1644_, lean_object* v_vals_1645_, lean_object* v_i_1646_, lean_object* v_entries_1647_){
_start:
{
size_t v_depth_boxed_1648_; lean_object* v_res_1649_; 
v_depth_boxed_1648_ = lean_unbox_usize(v_depth_1643_);
lean_dec(v_depth_1643_);
v_res_1649_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg(v_depth_boxed_1648_, v_keys_1644_, v_vals_1645_, v_i_1646_, v_entries_1647_);
lean_dec_ref(v_vals_1645_);
lean_dec_ref(v_keys_1644_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_1650_, lean_object* v_x_1651_, lean_object* v_x_1652_, lean_object* v_x_1653_, lean_object* v_x_1654_){
_start:
{
size_t v_x_6252__boxed_1655_; size_t v_x_6253__boxed_1656_; lean_object* v_res_1657_; 
v_x_6252__boxed_1655_ = lean_unbox_usize(v_x_1651_);
lean_dec(v_x_1651_);
v_x_6253__boxed_1656_ = lean_unbox_usize(v_x_1652_);
lean_dec(v_x_1652_);
v_res_1657_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(v_x_1650_, v_x_6252__boxed_1655_, v_x_6253__boxed_1656_, v_x_1653_, v_x_1654_);
return v_res_1657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1___redArg(lean_object* v_x_1658_, lean_object* v_x_1659_, lean_object* v_x_1660_){
_start:
{
uint64_t v___x_1661_; size_t v___x_1662_; size_t v___x_1663_; lean_object* v___x_1664_; 
v___x_1661_ = l_Lean_instHashableMVarId_hash(v_x_1659_);
v___x_1662_ = lean_uint64_to_usize(v___x_1661_);
v___x_1663_ = ((size_t)1ULL);
v___x_1664_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(v_x_1658_, v___x_1662_, v___x_1663_, v_x_1659_, v_x_1660_);
return v___x_1664_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(lean_object* v_mvarId_1665_, lean_object* v_val_1666_, lean_object* v___y_1667_){
_start:
{
lean_object* v___x_1669_; lean_object* v_mctx_1670_; lean_object* v_cache_1671_; lean_object* v_zetaDeltaFVarIds_1672_; lean_object* v_postponed_1673_; lean_object* v_diag_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1703_; 
v___x_1669_ = lean_st_ref_take(v___y_1667_);
v_mctx_1670_ = lean_ctor_get(v___x_1669_, 0);
v_cache_1671_ = lean_ctor_get(v___x_1669_, 1);
v_zetaDeltaFVarIds_1672_ = lean_ctor_get(v___x_1669_, 2);
v_postponed_1673_ = lean_ctor_get(v___x_1669_, 3);
v_diag_1674_ = lean_ctor_get(v___x_1669_, 4);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___x_1669_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1676_ = v___x_1669_;
v_isShared_1677_ = v_isSharedCheck_1703_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_diag_1674_);
lean_inc(v_postponed_1673_);
lean_inc(v_zetaDeltaFVarIds_1672_);
lean_inc(v_cache_1671_);
lean_inc(v_mctx_1670_);
lean_dec(v___x_1669_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1703_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v_depth_1678_; lean_object* v_levelAssignDepth_1679_; lean_object* v_lmvarCounter_1680_; lean_object* v_mvarCounter_1681_; lean_object* v_lDecls_1682_; lean_object* v_decls_1683_; lean_object* v_userNames_1684_; lean_object* v_lAssignment_1685_; lean_object* v_eAssignment_1686_; lean_object* v_dAssignment_1687_; lean_object* v_instanceTypedMVars_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1702_; 
v_depth_1678_ = lean_ctor_get(v_mctx_1670_, 0);
v_levelAssignDepth_1679_ = lean_ctor_get(v_mctx_1670_, 1);
v_lmvarCounter_1680_ = lean_ctor_get(v_mctx_1670_, 2);
v_mvarCounter_1681_ = lean_ctor_get(v_mctx_1670_, 3);
v_lDecls_1682_ = lean_ctor_get(v_mctx_1670_, 4);
v_decls_1683_ = lean_ctor_get(v_mctx_1670_, 5);
v_userNames_1684_ = lean_ctor_get(v_mctx_1670_, 6);
v_lAssignment_1685_ = lean_ctor_get(v_mctx_1670_, 7);
v_eAssignment_1686_ = lean_ctor_get(v_mctx_1670_, 8);
v_dAssignment_1687_ = lean_ctor_get(v_mctx_1670_, 9);
v_instanceTypedMVars_1688_ = lean_ctor_get(v_mctx_1670_, 10);
v_isSharedCheck_1702_ = !lean_is_exclusive(v_mctx_1670_);
if (v_isSharedCheck_1702_ == 0)
{
v___x_1690_ = v_mctx_1670_;
v_isShared_1691_ = v_isSharedCheck_1702_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_instanceTypedMVars_1688_);
lean_inc(v_dAssignment_1687_);
lean_inc(v_eAssignment_1686_);
lean_inc(v_lAssignment_1685_);
lean_inc(v_userNames_1684_);
lean_inc(v_decls_1683_);
lean_inc(v_lDecls_1682_);
lean_inc(v_mvarCounter_1681_);
lean_inc(v_lmvarCounter_1680_);
lean_inc(v_levelAssignDepth_1679_);
lean_inc(v_depth_1678_);
lean_dec(v_mctx_1670_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1702_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1692_ = lean_box(0);
v___x_1693_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1___redArg(v_eAssignment_1686_, v_mvarId_1665_, v_val_1666_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set(v___x_1690_, 8, v___x_1693_);
v___x_1695_ = v___x_1690_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_depth_1678_);
lean_ctor_set(v_reuseFailAlloc_1701_, 1, v_levelAssignDepth_1679_);
lean_ctor_set(v_reuseFailAlloc_1701_, 2, v_lmvarCounter_1680_);
lean_ctor_set(v_reuseFailAlloc_1701_, 3, v_mvarCounter_1681_);
lean_ctor_set(v_reuseFailAlloc_1701_, 4, v_lDecls_1682_);
lean_ctor_set(v_reuseFailAlloc_1701_, 5, v_decls_1683_);
lean_ctor_set(v_reuseFailAlloc_1701_, 6, v_userNames_1684_);
lean_ctor_set(v_reuseFailAlloc_1701_, 7, v_lAssignment_1685_);
lean_ctor_set(v_reuseFailAlloc_1701_, 8, v___x_1693_);
lean_ctor_set(v_reuseFailAlloc_1701_, 9, v_dAssignment_1687_);
lean_ctor_set(v_reuseFailAlloc_1701_, 10, v_instanceTypedMVars_1688_);
v___x_1695_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
lean_object* v___x_1697_; 
if (v_isShared_1677_ == 0)
{
lean_ctor_set(v___x_1676_, 0, v___x_1695_);
v___x_1697_ = v___x_1676_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1700_; 
v_reuseFailAlloc_1700_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1700_, 0, v___x_1695_);
lean_ctor_set(v_reuseFailAlloc_1700_, 1, v_cache_1671_);
lean_ctor_set(v_reuseFailAlloc_1700_, 2, v_zetaDeltaFVarIds_1672_);
lean_ctor_set(v_reuseFailAlloc_1700_, 3, v_postponed_1673_);
lean_ctor_set(v_reuseFailAlloc_1700_, 4, v_diag_1674_);
v___x_1697_ = v_reuseFailAlloc_1700_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
lean_object* v___x_1698_; uint8_t v_tag_1699_; 
v___x_1698_ = lean_st_ref_put(v___y_1667_, v___x_1697_);
v_tag_1699_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1699_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg___boxed(lean_object* v_mvarId_1704_, lean_object* v_val_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_){
_start:
{
lean_object* v_res_1708_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_1704_, v_val_1705_, v___y_1706_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1706_);
return v_res_1708_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_MVarId_apply_spec__2(lean_object* v_a_1709_, lean_object* v_x_1710_){
_start:
{
if (!lean_is_scalar(v_x_1710_))
{
lean_object* v_head_1712_; lean_object* v_tail_1713_; uint8_t v___x_1714_; 
v_head_1712_ = lean_ctor_get(v_x_1710_, 0);
v_tail_1713_ = lean_ctor_get(v_x_1710_, 1);
v___x_1714_ = l_Lean_instBEqMVarId_beq(v_a_1709_, v_head_1712_);
if (v___x_1714_ == 0)
{
v_x_1710_ = v_tail_1713_;
goto _start;
}
else
{
return v___x_1714_;
}
}
else
{
uint8_t v___x_1711_; 
v___x_1711_ = 0;
return v___x_1711_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_MVarId_apply_spec__2___boxed(lean_object* v_a_1716_, lean_object* v_x_1717_){
_start:
{
uint8_t v_res_1718_; lean_object* v_r_1719_; 
v_res_1718_ = l_List_elem___at___00Lean_MVarId_apply_spec__2(v_a_1716_, v_x_1717_);
lean_dec(v_x_1717_);
lean_dec(v_a_1716_);
v_r_1719_ = lean_box(v_res_1718_);
return v_r_1719_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4(lean_object* v_a_1720_, lean_object* v_as_1721_, size_t v_i_1722_, size_t v_stop_1723_, lean_object* v_b_1724_){
_start:
{
lean_object* v___y_1726_; uint8_t v___x_1730_; 
v___x_1730_ = lean_usize_dec_eq(v_i_1722_, v_stop_1723_);
if (v___x_1730_ == 0)
{
lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1731_ = lean_array_uget_borrowed(v_as_1721_, v_i_1722_);
v___x_1732_ = l_List_elem___at___00Lean_MVarId_apply_spec__2(v___x_1731_, v_a_1720_);
if (v___x_1732_ == 0)
{
lean_object* v___x_1733_; 
lean_inc(v___x_1731_);
v___x_1733_ = lean_array_push(v_b_1724_, v___x_1731_);
v___y_1726_ = v___x_1733_;
goto v___jp_1725_;
}
else
{
v___y_1726_ = v_b_1724_;
goto v___jp_1725_;
}
}
else
{
return v_b_1724_;
}
v___jp_1725_:
{
size_t v___x_1727_; size_t v___x_1728_; 
v___x_1727_ = ((size_t)1ULL);
v___x_1728_ = lean_usize_add(v_i_1722_, v___x_1727_);
v_i_1722_ = v___x_1728_;
v_b_1724_ = v___y_1726_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4___boxed(lean_object* v_a_1734_, lean_object* v_as_1735_, lean_object* v_i_1736_, lean_object* v_stop_1737_, lean_object* v_b_1738_){
_start:
{
size_t v_i_boxed_1739_; size_t v_stop_boxed_1740_; lean_object* v_res_1741_; 
v_i_boxed_1739_ = lean_unbox_usize(v_i_1736_);
lean_dec(v_i_1736_);
v_stop_boxed_1740_ = lean_unbox_usize(v_stop_1737_);
lean_dec(v_stop_1737_);
v_res_1741_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4(v_a_1734_, v_as_1735_, v_i_boxed_1739_, v_stop_boxed_1740_, v_b_1738_);
lean_dec_ref(v_as_1735_);
lean_dec(v_a_1734_);
return v_res_1741_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_apply___lam__0(lean_object* v_mvarId_1742_, lean_object* v___x_1743_, lean_object* v_e_1744_, lean_object* v_cfg_1745_, lean_object* v_term_x3f_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; lean_object* v___y_1770_; lean_object* v___y_1771_; lean_object* v___y_1772_; lean_object* v___y_1773_; lean_object* v_a_1774_; lean_object* v___y_1789_; uint8_t v___y_1790_; 
lean_inc(v___x_1743_);
lean_inc(v_mvarId_1742_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_1742_, v___x_1743_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v___y_1789_ = _res.v0;
v___y_1790_ = _res.v1;
}
if (v___y_1790_ == 0)
{
lean_object* v___y_1791_; uint8_t v___y_1792_; 
lean_dec(v___y_1789_);
lean_inc(v_mvarId_1742_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1742_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
lean_object* v___x_1793_; 
lean_inc_ref(v_e_1744_);
v___x_1793_ = lean_infer_type(v_e_1744_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
if (lean_ptr_tag(v___x_1793_) == 0)
{
lean_object* v_a_1794_; lean_object* v_rangeNumArgs_1796_; lean_object* v_lower_1797_; lean_object* v___y_1798_; lean_object* v___y_1799_; lean_object* v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
v_a_1794_ = lean_ctor_get(v___x_1793_, 0);
lean_inc_n(v_a_1794_, 2);
lean_dec_ref_known(v___x_1793_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgsAux(v_a_1794_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
if (v___y_1828_ == 0)
{
lean_object* v_snd_1829_; uint8_t v___x_1830_; 
v_snd_1829_ = lean_ctor_get(v___y_1827_, 1);
v___x_1830_ = lean_unbox(v_snd_1829_);
if (v___x_1830_ == 0)
{
lean_object* v_fst_1831_; lean_object* v___x_1833_; uint8_t v_isShared_1834_; uint8_t v_isSharedCheck_1844_; 
v_fst_1831_ = lean_ctor_get(v___y_1827_, 0);
v_isSharedCheck_1844_ = !lean_is_exclusive(v___y_1827_);
if (v_isSharedCheck_1844_ == 0)
{
lean_object* v_unused_1845_; 
v_unused_1845_ = lean_ctor_get(v___y_1827_, 1);
lean_dec(v_unused_1845_);
v___x_1833_ = v___y_1827_;
v_isShared_1834_ = v_isSharedCheck_1844_;
goto v_resetjp_1832_;
}
else
{
lean_inc(v_fst_1831_);
lean_dec(v___y_1827_);
v___x_1833_ = lean_box(0);
v_isShared_1834_ = v_isSharedCheck_1844_;
goto v_resetjp_1832_;
}
v_resetjp_1832_:
{
lean_object* v___y_1835_; uint8_t v___y_1836_; 
lean_inc(v___y_1791_);
{
struct lean_results_1 _res = l_Lean_Meta_getExpectedNumArgs(v___y_1791_, v___y_1747_, v___y_1748_, v___y_1749_, v___y_1750_);
v___y_1835_ = _res.v0;
v___y_1836_ = _res.v1;
}
if (v___y_1836_ == 0)
{
lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1841_; 
v___x_1837_ = lean_nat_sub(v_fst_1831_, v___y_1835_);
lean_dec(v___y_1835_);
v___x_1838_ = lean_unsigned_to_nat(1u);
v___x_1839_ = lean_nat_add(v_fst_1831_, v___x_1838_);
lean_dec(v_fst_1831_);
lean_inc(v___x_1837_);
if (v_isShared_1834_ == 0)
{
lean_ctor_set(v___x_1833_, 1, v___x_1839_);
lean_ctor_set(v___x_1833_, 0, v___x_1837_);
v___x_1841_ = v___x_1833_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1842_; 
v_reuseFailAlloc_1842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1842_, 0, v___x_1837_);
lean_ctor_set(v_reuseFailAlloc_1842_, 1, v___x_1839_);
v___x_1841_ = v_reuseFailAlloc_1842_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
v_rangeNumArgs_1796_ = v___x_1841_;
v_lower_1797_ = v___x_1837_;
v___y_1798_ = v___y_1747_;
v___y_1799_ = v___y_1748_;
v___y_1800_ = v___y_1749_;
v___y_1801_ = v___y_1750_;
goto v___jp_1795_;
}
}
else
{
uint8_t v_tag_1843_; 
lean_del_object(v___x_1833_);
lean_dec(v_fst_1831_);
lean_dec(v_a_1794_);
lean_dec(v___y_1791_);
lean_dec(v_term_x3f_1746_);
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_tag_1843_ = 1;
struct lean_results_1 _res = {v___y_1835_, v_tag_1843_};
return _res;
}
}
}
else
{
lean_object* v_fst_1846_; lean_object* v___x_1848_; uint8_t v_isShared_1849_; uint8_t v_isSharedCheck_1855_; 
v_fst_1846_ = lean_ctor_get(v___y_1827_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___y_1827_);
if (v_isSharedCheck_1855_ == 0)
{
lean_object* v_unused_1856_; 
v_unused_1856_ = lean_ctor_get(v___y_1827_, 1);
lean_dec(v_unused_1856_);
v___x_1848_ = v___y_1827_;
v_isShared_1849_ = v_isSharedCheck_1855_;
goto v_resetjp_1847_;
}
else
{
lean_inc(v_fst_1846_);
lean_dec(v___y_1827_);
v___x_1848_ = lean_box(0);
v_isShared_1849_ = v_isSharedCheck_1855_;
goto v_resetjp_1847_;
}
v_resetjp_1847_:
{
lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1853_; 
v___x_1850_ = lean_unsigned_to_nat(1u);
v___x_1851_ = lean_nat_add(v_fst_1846_, v___x_1850_);
lean_inc(v_fst_1846_);
if (v_isShared_1849_ == 0)
{
lean_ctor_set(v___x_1848_, 1, v___x_1851_);
v___x_1853_ = v___x_1848_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_fst_1846_);
lean_ctor_set(v_reuseFailAlloc_1854_, 1, v___x_1851_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
v_rangeNumArgs_1796_ = v___x_1853_;
v_lower_1797_ = v_fst_1846_;
v___y_1798_ = v___y_1747_;
v___y_1799_ = v___y_1748_;
v___y_1800_ = v___y_1749_;
v___y_1801_ = v___y_1750_;
goto v___jp_1795_;
}
}
}
}
else
{
uint8_t v_tag_1857_; 
lean_dec(v_a_1794_);
lean_dec(v___y_1791_);
lean_dec(v_term_x3f_1746_);
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_tag_1857_ = 1;
struct lean_results_1 _res = {v___y_1827_, v_tag_1857_};
return _res;
}
v___jp_1795_:
{
lean_object* v___y_1802_; uint8_t v___y_1803_; 
lean_inc(v_mvarId_1742_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_apply_go(v_mvarId_1742_, v_cfg_1745_, v_term_x3f_1746_, v___y_1791_, v_a_1794_, v_rangeNumArgs_1796_, v_lower_1797_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v___y_1802_ = _res.v0;
v___y_1803_ = _res.v1;
}
lean_dec_ref(v_rangeNumArgs_1796_);
if (v___y_1803_ == 0)
{
lean_object* v_fst_1804_; lean_object* v_snd_1805_; uint8_t v_newGoals_1806_; uint8_t v_synthAssignedInstances_1807_; uint8_t v_allowSynthFailures_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v_fst_1804_ = lean_ctor_get(v___y_1802_, 0);
lean_inc(v_fst_1804_);
v_snd_1805_ = lean_ctor_get(v___y_1802_, 1);
lean_inc_n(v_snd_1805_, 2);
lean_dec(v___y_1802_);
v_newGoals_1806_ = lean_ctor_get_uint8(v_cfg_1745_, 0);
v_synthAssignedInstances_1807_ = lean_ctor_get_uint8(v_cfg_1745_, 1);
v_allowSynthFailures_1808_ = lean_ctor_get_uint8(v_cfg_1745_, 2);
lean_inc(v_mvarId_1742_);
{
struct lean_results_1 _res = l_Lean_Meta_postprocessAppMVars(v___x_1743_, v_mvarId_1742_, v_fst_1804_, v_snd_1805_, v_synthAssignedInstances_1807_, v_allowSynthFailures_1808_, v___y_1798_, v___y_1799_, v___y_1800_, v___y_1801_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___y_1811_; uint8_t v___y_1812_; lean_object* v___x_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; uint8_t v___x_1819_; 
lean_dec(v___y_1809_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(v_e_1744_, v___y_1799_);
v___y_1811_ = _res.v0;
v___y_1812_ = _res.v1;
}
lean_inc(v___y_1811_);
v___x_1813_ = l_Lean_mkAppN(v___y_1811_, v_fst_1804_);
lean_inc(v_mvarId_1742_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_1742_, v___x_1813_, v___y_1799_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
lean_dec(v___y_1814_);
v___x_1816_ = lean_unsigned_to_nat(0u);
v___x_1817_ = lean_array_get_size(v_fst_1804_);
v___x_1818_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_synthAppInstances_step___closed__0));
v___x_1819_ = lean_nat_dec_lt(v___x_1816_, v___x_1817_);
if (v___x_1819_ == 0)
{
lean_dec(v_fst_1804_);
v___y_1766_ = v___y_1799_;
v___y_1767_ = v___y_1800_;
v___y_1768_ = v___y_1798_;
v___y_1769_ = v_newGoals_1806_;
v___y_1770_ = v___y_1801_;
v___y_1771_ = v_snd_1805_;
v___y_1772_ = v___x_1816_;
v___y_1773_ = v___y_1811_;
v_a_1774_ = v___x_1818_;
goto v___jp_1765_;
}
else
{
size_t v___x_1820_; size_t v___x_1821_; lean_object* v___y_1822_; uint8_t v___y_1823_; 
v___x_1820_ = ((size_t)0ULL);
v___x_1821_ = lean_usize_of_nat(v___x_1817_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg(v_fst_1804_, v___x_1820_, v___x_1821_, v___x_1818_, v___y_1799_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
lean_dec(v_fst_1804_);
if (v___y_1823_ == 0)
{
v___y_1766_ = v___y_1799_;
v___y_1767_ = v___y_1800_;
v___y_1768_ = v___y_1798_;
v___y_1769_ = v_newGoals_1806_;
v___y_1770_ = v___y_1801_;
v___y_1771_ = v_snd_1805_;
v___y_1772_ = v___x_1816_;
v___y_1773_ = v___y_1811_;
v_a_1774_ = v___y_1822_;
goto v___jp_1765_;
}
else
{
uint8_t v_tag_1824_; 
lean_dec(v___y_1811_);
lean_dec(v_snd_1805_);
lean_dec(v_mvarId_1742_);
v_tag_1824_ = 1;
struct lean_results_1 _res = {v___y_1822_, v_tag_1824_};
return _res;
}
}
}
else
{
uint8_t v_tag_1825_; 
lean_dec(v_snd_1805_);
lean_dec(v_fst_1804_);
lean_dec_ref(v_e_1744_);
lean_dec(v_mvarId_1742_);
v_tag_1825_ = 1;
struct lean_results_1 _res = {v___y_1809_, v_tag_1825_};
return _res;
}
}
else
{
uint8_t v_tag_1826_; 
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_tag_1826_ = 1;
struct lean_results_1 _res = {v___y_1802_, v_tag_1826_};
return _res;
}
}
}
else
{
lean_object* v_a_1858_; uint8_t v_tag_1859_; 
lean_dec(v___y_1791_);
lean_dec(v_term_x3f_1746_);
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_a_1858_ = lean_ctor_get(v___x_1793_, 0);
lean_inc(v_a_1858_);
lean_dec_ref_known(v___x_1793_, 1);
v_tag_1859_ = 1;
struct lean_results_1 _res = {v_a_1858_, v_tag_1859_};
return _res;
}
}
else
{
uint8_t v_tag_1860_; 
lean_dec(v_term_x3f_1746_);
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1860_};
return _res;
}
}
else
{
uint8_t v_tag_1861_; 
lean_dec(v_term_x3f_1746_);
lean_dec_ref(v_e_1744_);
lean_dec(v___x_1743_);
lean_dec(v_mvarId_1742_);
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1789_, v_tag_1861_};
return _res;
}
v___jp_1752_:
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___y_1761_; uint8_t v___y_1762_; 
v___x_1759_ = lean_array_to_list(v___y_1758_);
v___x_1760_ = l_List_appendTR___redArg(v___y_1753_, v___x_1759_);
lean_inc(v___x_1760_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_MVarId_apply_spec__3(v___x_1760_, v___y_1756_, v___y_1754_, v___y_1755_, v___y_1757_);
v___y_1761_ = _res.v0;
v___y_1762_ = _res.v1;
}
if (v___y_1762_ == 0)
{
uint8_t v_tag_1763_; 
lean_dec(v___y_1761_);
v_tag_1763_ = 0;
struct lean_results_1 _res = {v___x_1760_, v_tag_1763_};
return _res;
}
else
{
uint8_t v_tag_1764_; 
lean_dec(v___x_1760_);
v_tag_1764_ = 1;
struct lean_results_1 _res = {v___y_1761_, v_tag_1764_};
return _res;
}
}
v___jp_1765_:
{
lean_object* v___y_1775_; uint8_t v___y_1776_; 
{
struct lean_results_1 _res = l_Lean_Meta_appendParentTag(v_mvarId_1742_, v_a_1774_, v___y_1771_, v___y_1768_, v___y_1766_, v___y_1767_, v___y_1770_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
lean_dec_ref(v___y_1771_);
if (v___y_1776_ == 0)
{
lean_object* v___y_1777_; uint8_t v___y_1778_; 
lean_dec(v___y_1775_);
{
struct lean_results_1 _res = l_Lean_Meta_getMVarsNoDelayed(v___y_1773_, v___y_1768_, v___y_1766_, v___y_1767_, v___y_1770_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
lean_object* v___y_1779_; uint8_t v___y_1780_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_reorderGoals(v_a_1774_, v___y_1769_, v___y_1768_, v___y_1766_, v___y_1767_, v___y_1770_);
v___y_1779_ = _res.v0;
v___y_1780_ = _res.v1;
}
if (v___y_1780_ == 0)
{
lean_object* v___x_1781_; lean_object* v___x_1782_; uint8_t v___x_1783_; 
v___x_1781_ = lean_array_get_size(v___y_1777_);
v___x_1782_ = lean_mk_empty_array_with_capacity(v___y_1772_);
v___x_1783_ = lean_nat_dec_lt(v___y_1772_, v___x_1781_);
if (v___x_1783_ == 0)
{
lean_dec(v___y_1777_);
v___y_1753_ = v___y_1779_;
v___y_1754_ = v___y_1766_;
v___y_1755_ = v___y_1767_;
v___y_1756_ = v___y_1768_;
v___y_1757_ = v___y_1770_;
v___y_1758_ = v___x_1782_;
goto v___jp_1752_;
}
else
{
size_t v___x_1784_; size_t v___x_1785_; lean_object* v___x_1786_; 
v___x_1784_ = ((size_t)0ULL);
v___x_1785_ = lean_usize_of_nat(v___x_1781_);
v___x_1786_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__4(v___y_1779_, v___y_1777_, v___x_1784_, v___x_1785_, v___x_1782_);
lean_dec(v___y_1777_);
v___y_1753_ = v___y_1779_;
v___y_1754_ = v___y_1766_;
v___y_1755_ = v___y_1767_;
v___y_1756_ = v___y_1768_;
v___y_1757_ = v___y_1770_;
v___y_1758_ = v___x_1786_;
goto v___jp_1752_;
}
}
else
{
lean_dec(v___y_1777_);
struct lean_results_1 _res = {v___y_1779_, v___y_1780_};
return _res;
}
}
else
{
uint8_t v_tag_1787_; 
lean_dec_ref(v_a_1774_);
v_tag_1787_ = 1;
struct lean_results_1 _res = {v___y_1777_, v_tag_1787_};
return _res;
}
}
else
{
uint8_t v_tag_1788_; 
lean_dec_ref(v_a_1774_);
lean_dec_ref(v___y_1773_);
v_tag_1788_ = 1;
struct lean_results_1 _res = {v___y_1775_, v_tag_1788_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_apply___lam__0___boxed(lean_object* v_mvarId_1862_, lean_object* v___x_1863_, lean_object* v_e_1864_, lean_object* v_cfg_1865_, lean_object* v_term_x3f_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_){
_start:
{
lean_object* v_res_1872_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply___lam__0(v_mvarId_1862_, v___x_1863_, v_e_1864_, v_cfg_1865_, v_term_x3f_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_);
v_res_1872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1872_, 0, _res.v0);
}
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec_ref(v___y_1867_);
lean_dec_ref(v_cfg_1865_);
return v_res_1872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_apply(lean_object* v_mvarId_1873_, lean_object* v_e_1874_, lean_object* v_cfg_1875_, lean_object* v_term_x3f_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v___x_1882_; lean_object* v___f_1883_; 
v___x_1882_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7));
lean_inc(v_mvarId_1873_);
v___f_1883_ = lean_alloc_closure((void*)(l_Lean_MVarId_apply___lam__0___boxed), 10, 5);
lean_closure_set(v___f_1883_, 0, v_mvarId_1873_);
lean_closure_set(v___f_1883_, 1, v___x_1882_);
lean_closure_set(v___f_1883_, 2, v_e_1874_);
lean_closure_set(v___f_1883_, 3, v_cfg_1875_);
lean_closure_set(v___f_1883_, 4, v_term_x3f_1876_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_1873_, v___f_1883_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_apply___boxed(lean_object* v_mvarId_1886_, lean_object* v_e_1887_, lean_object* v_cfg_1888_, lean_object* v_term_x3f_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_){
_start:
{
lean_object* v_res_1895_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_1886_, v_e_1887_, v_cfg_1888_, v_term_x3f_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_);
v_res_1895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1895_, 0, _res.v0);
}
lean_dec(v_a_1893_);
lean_dec_ref(v_a_1892_);
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
return v_res_1895_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1(lean_object* v_mvarId_1896_, lean_object* v_val_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_1896_, v_val_1897_, v___y_1899_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___boxed(lean_object* v_mvarId_1905_, lean_object* v_val_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_res_1912_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1(v_mvarId_1905_, v_val_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_);
v_res_1912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1912_, 0, _res.v0);
}
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
return v_res_1912_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5(lean_object* v_as_1913_, size_t v_i_1914_, size_t v_stop_1915_, lean_object* v_b_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___redArg(v_as_1913_, v_i_1914_, v_stop_1915_, v_b_1916_, v___y_1918_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5___boxed(lean_object* v_as_1924_, lean_object* v_i_1925_, lean_object* v_stop_1926_, lean_object* v_b_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
size_t v_i_boxed_1933_; size_t v_stop_boxed_1934_; lean_object* v_res_1935_; 
v_i_boxed_1933_ = lean_unbox_usize(v_i_1925_);
lean_dec(v_i_1925_);
v_stop_boxed_1934_ = lean_unbox_usize(v_stop_1926_);
lean_dec(v_stop_1926_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_MVarId_apply_spec__5(v_as_1924_, v_i_boxed_1933_, v_stop_boxed_1934_, v_b_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
lean_dec_ref(v_as_1924_);
return v_res_1935_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1(lean_object* v_00_u03b2_1936_, lean_object* v_x_1937_, lean_object* v_x_1938_, lean_object* v_x_1939_){
_start:
{
lean_object* v___x_1940_; 
v___x_1940_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1___redArg(v_x_1937_, v_x_1938_, v_x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_1941_, lean_object* v_x_1942_, size_t v_x_1943_, size_t v_x_1944_, lean_object* v_x_1945_, lean_object* v_x_1946_){
_start:
{
lean_object* v___x_1947_; 
v___x_1947_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___redArg(v_x_1942_, v_x_1943_, v_x_1944_, v_x_1945_, v_x_1946_);
return v___x_1947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1948_, lean_object* v_x_1949_, lean_object* v_x_1950_, lean_object* v_x_1951_, lean_object* v_x_1952_, lean_object* v_x_1953_){
_start:
{
size_t v_x_6834__boxed_1954_; size_t v_x_6835__boxed_1955_; lean_object* v_res_1956_; 
v_x_6834__boxed_1954_ = lean_unbox_usize(v_x_1950_);
lean_dec(v_x_1950_);
v_x_6835__boxed_1955_ = lean_unbox_usize(v_x_1951_);
lean_dec(v_x_1951_);
v_res_1956_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3(v_00_u03b2_1948_, v_x_1949_, v_x_6834__boxed_1954_, v_x_6835__boxed_1955_, v_x_1952_, v_x_1953_);
return v_res_1956_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_1957_, lean_object* v_n_1958_, lean_object* v_k_1959_, lean_object* v_v_1960_){
_start:
{
lean_object* v___x_1961_; 
v___x_1961_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8___redArg(v_n_1958_, v_k_1959_, v_v_1960_);
return v___x_1961_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9(lean_object* v_00_u03b2_1962_, size_t v_depth_1963_, lean_object* v_keys_1964_, lean_object* v_vals_1965_, lean_object* v_heq_1966_, lean_object* v_i_1967_, lean_object* v_entries_1968_){
_start:
{
lean_object* v___x_1969_; 
v___x_1969_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___redArg(v_depth_1963_, v_keys_1964_, v_vals_1965_, v_i_1967_, v_entries_1968_);
return v___x_1969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9___boxed(lean_object* v_00_u03b2_1970_, lean_object* v_depth_1971_, lean_object* v_keys_1972_, lean_object* v_vals_1973_, lean_object* v_heq_1974_, lean_object* v_i_1975_, lean_object* v_entries_1976_){
_start:
{
size_t v_depth_boxed_1977_; lean_object* v_res_1978_; 
v_depth_boxed_1977_ = lean_unbox_usize(v_depth_1971_);
lean_dec(v_depth_1971_);
v_res_1978_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__9(v_00_u03b2_1970_, v_depth_boxed_1977_, v_keys_1972_, v_vals_1973_, v_heq_1974_, v_i_1975_, v_entries_1976_);
lean_dec_ref(v_vals_1973_);
lean_dec_ref(v_keys_1972_);
return v_res_1978_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9(lean_object* v_00_u03b2_1979_, lean_object* v_x_1980_, lean_object* v_x_1981_, lean_object* v_x_1982_, lean_object* v_x_1983_){
_start:
{
lean_object* v___x_1984_; 
v___x_1984_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1_spec__1_spec__3_spec__8_spec__9___redArg(v_x_1980_, v_x_1981_, v_x_1982_, v_x_1983_);
return v___x_1984_;
}
}
static lean_object* _init_l_Lean_MVarId_applyConst___closed__1(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; 
v___x_1986_ = ((lean_object*)(l_Lean_MVarId_applyConst___closed__0));
v___x_1987_ = l_Lean_stringToMessageData(v___x_1986_);
return v___x_1987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyConst(lean_object* v_mvar_1988_, lean_object* v_c_1989_, lean_object* v_cfg_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_){
_start:
{
lean_object* v___y_1996_; uint8_t v___y_1997_; 
lean_inc(v_c_1989_);
{
struct lean_results_1 _res = l_Lean_Meta_mkConstWithFreshMVarLevels(v_c_1989_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
v___y_1996_ = _res.v0;
v___y_1997_ = _res.v1;
}
if (v___y_1997_ == 0)
{
lean_object* v___x_1998_; uint8_t v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; lean_object* v___x_2003_; 
v___x_1998_ = lean_obj_once(&l_Lean_MVarId_applyConst___closed__1, &l_Lean_MVarId_applyConst___closed__1_once, _init_l_Lean_MVarId_applyConst___closed__1);
v___x_1999_ = 0;
v___x_2000_ = l_Lean_MessageData_ofConstName(v_c_1989_, v___x_1999_);
v___x_2001_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_1998_);
lean_ctor_set(v___x_2001_, 1, v___x_2000_);
v___x_2002_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2002_, 0, v___x_2001_);
lean_ctor_set(v___x_2002_, 1, v___x_1998_);
v___x_2003_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2003_, 0, v___x_2002_);
return l_Lean_MVarId_apply(v_mvar_1988_, v___y_1996_, v_cfg_1990_, v___x_2003_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_);
}
else
{
uint8_t v_tag_2006_; 
lean_dec_ref(v_cfg_1990_);
lean_dec(v_c_1989_);
lean_dec(v_mvar_1988_);
v_tag_2006_ = 1;
struct lean_results_1 _res = {v___y_1996_, v_tag_2006_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyConst___boxed(lean_object* v_mvar_2007_, lean_object* v_c_2008_, lean_object* v_cfg_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_){
_start:
{
lean_object* v_res_2015_; 
{
struct lean_results_1 _res = l_Lean_MVarId_applyConst(v_mvar_2007_, v_c_2008_, v_cfg_2009_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
v_res_2015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2015_, 0, _res.v0);
}
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
lean_dec_ref(v_a_2010_);
return v_res_2015_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1(lean_object* v_msgData_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
lean_object* v___x_2022_; lean_object* v_env_2023_; uint8_t v___x_2024_; lean_object* v_env_2025_; lean_object* v___x_2026_; lean_object* v_toCold_2027_; lean_object* v_mctx_2028_; lean_object* v_lctx_2029_; lean_object* v_options_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; uint8_t v_tag_2033_; 
v___x_2022_ = lean_st_ref_get(v___y_2020_);
v_env_2023_ = lean_ctor_get(v___x_2022_, 0);
lean_inc_ref(v_env_2023_);
lean_dec(v___x_2022_);
v___x_2024_ = 0;
v_env_2025_ = l_Lean_Environment_setRecordingDeps(v_env_2023_, v___x_2024_);
v___x_2026_ = lean_st_ref_get(v___y_2018_);
v_toCold_2027_ = lean_ctor_get(v___y_2019_, 0);
v_mctx_2028_ = lean_ctor_get(v___x_2026_, 0);
lean_inc_ref(v_mctx_2028_);
lean_dec(v___x_2026_);
v_lctx_2029_ = lean_ctor_get(v___y_2017_, 2);
v_options_2030_ = lean_ctor_get(v_toCold_2027_, 2);
lean_inc_ref(v_options_2030_);
lean_inc_ref(v_lctx_2029_);
v___x_2031_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2031_, 0, v_env_2025_);
lean_ctor_set(v___x_2031_, 1, v_mctx_2028_);
lean_ctor_set(v___x_2031_, 2, v_lctx_2029_);
lean_ctor_set(v___x_2031_, 3, v_options_2030_);
v___x_2032_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2031_);
lean_ctor_set(v___x_2032_, 1, v_msgData_2016_);
v_tag_2033_ = 0;
struct lean_results_1 _res = {v___x_2032_, v_tag_2033_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1___boxed(lean_object* v_msgData_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_){
_start:
{
lean_object* v_res_2040_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1(v_msgData_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_);
v_res_2040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2040_, 0, _res.v0);
}
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
return v_res_2040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(lean_object* v_msg_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_){
_start:
{
lean_object* v_ref_2047_; lean_object* v___y_2048_; uint8_t v___y_2049_; lean_object* v___x_2050_; uint8_t v_tag_2051_; 
v_ref_2047_ = lean_ctor_get(v___y_2044_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_MVarId_applyN_spec__1_spec__1(v_msg_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_);
v___y_2048_ = _res.v0;
v___y_2049_ = _res.v1;
}
lean_inc(v_ref_2047_);
v___x_2050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2050_, 0, v_ref_2047_);
lean_ctor_set(v___x_2050_, 1, v___y_2048_);
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___x_2050_, v_tag_2051_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg___boxed(lean_object* v_msg_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
lean_object* v_res_2058_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v_msg_2052_, v___y_2053_, v___y_2054_, v___y_2055_, v___y_2056_);
v_res_2058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2058_, 0, _res.v0);
}
lean_dec(v___y_2056_);
lean_dec_ref(v___y_2055_);
lean_dec(v___y_2054_);
lean_dec_ref(v___y_2053_);
return v_res_2058_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0(size_t v_sz_2059_, size_t v_i_2060_, lean_object* v_bs_2061_){
_start:
{
uint8_t v___x_2062_; 
v___x_2062_ = lean_usize_dec_lt(v_i_2060_, v_sz_2059_);
if (v___x_2062_ == 0)
{
return v_bs_2061_;
}
else
{
lean_object* v_v_2063_; lean_object* v___x_2064_; lean_object* v_bs_x27_2065_; lean_object* v___x_2066_; size_t v___x_2067_; size_t v___x_2068_; lean_object* v___x_2069_; 
v_v_2063_ = lean_array_uget(v_bs_2061_, v_i_2060_);
v___x_2064_ = lean_unsigned_to_nat(0u);
v_bs_x27_2065_ = lean_array_uset(v_bs_2061_, v_i_2060_, v___x_2064_);
v___x_2066_ = l_Lean_Expr_mvarId_x21(v_v_2063_);
lean_dec(v_v_2063_);
v___x_2067_ = ((size_t)1ULL);
v___x_2068_ = lean_usize_add(v_i_2060_, v___x_2067_);
v___x_2069_ = lean_array_uset(v_bs_x27_2065_, v_i_2060_, v___x_2066_);
v_i_2060_ = v___x_2068_;
v_bs_2061_ = v___x_2069_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0___boxed(lean_object* v_sz_2071_, lean_object* v_i_2072_, lean_object* v_bs_2073_){
_start:
{
size_t v_sz_boxed_2074_; size_t v_i_boxed_2075_; lean_object* v_res_2076_; 
v_sz_boxed_2074_ = lean_unbox_usize(v_sz_2071_);
lean_dec(v_sz_2071_);
v_i_boxed_2075_ = lean_unbox_usize(v_i_2072_);
lean_dec(v_i_2072_);
v_res_2076_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0(v_sz_boxed_2074_, v_i_boxed_2075_, v_bs_2073_);
return v_res_2076_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2078_; lean_object* v___x_2079_; 
v___x_2078_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__0));
v___x_2079_ = l_Lean_stringToMessageData(v___x_2078_);
return v___x_2079_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__3(void){
_start:
{
lean_object* v___x_2081_; lean_object* v___x_2082_; 
v___x_2081_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__2));
v___x_2082_ = l_Lean_stringToMessageData(v___x_2081_);
return v___x_2082_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__5(void){
_start:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; 
v___x_2084_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__4));
v___x_2085_ = l_Lean_stringToMessageData(v___x_2084_);
return v___x_2085_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__7(void){
_start:
{
lean_object* v___x_2087_; lean_object* v___x_2088_; 
v___x_2087_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__6));
v___x_2088_ = l_Lean_stringToMessageData(v___x_2087_);
return v___x_2088_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__9(void){
_start:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; 
v___x_2090_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__8));
v___x_2091_ = l_Lean_stringToMessageData(v___x_2090_);
return v___x_2091_;
}
}
static lean_object* _init_l_Lean_MVarId_applyN___lam__0___closed__11(void){
_start:
{
lean_object* v___x_2093_; lean_object* v___x_2094_; 
v___x_2093_ = ((lean_object*)(l_Lean_MVarId_applyN___lam__0___closed__10));
v___x_2094_ = l_Lean_stringToMessageData(v___x_2093_);
return v___x_2094_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyN___lam__0(lean_object* v_mvarId_2095_, lean_object* v___x_2096_, lean_object* v_e_2097_, lean_object* v_n_2098_, uint8_t v_useApproxDefEq_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
lean_object* v___y_2105_; uint8_t v___y_2106_; 
lean_inc(v_mvarId_2095_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2095_, v___x_2096_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
v___y_2105_ = _res.v0;
v___y_2106_ = _res.v1;
}
if (v___y_2106_ == 0)
{
lean_object* v___y_2107_; uint8_t v___y_2108_; 
lean_dec(v___y_2105_);
lean_inc(v_mvarId_2095_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2095_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
v___y_2107_ = _res.v0;
v___y_2108_ = _res.v1;
}
if (v___y_2108_ == 0)
{
lean_object* v___x_2109_; 
lean_inc_ref(v_e_2097_);
v___x_2109_ = lean_infer_type(v_e_2097_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v___x_2112_; uint8_t v_isShared_2113_; uint8_t v_isSharedCheck_2187_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
v_isSharedCheck_2187_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2187_ == 0)
{
v___x_2112_ = v___x_2109_;
v_isShared_2113_ = v_isSharedCheck_2187_;
goto v_resetjp_2111_;
}
else
{
lean_inc(v_a_2110_);
lean_dec(v___x_2109_);
v___x_2112_ = lean_box(0);
v_isShared_2113_ = v_isSharedCheck_2187_;
goto v_resetjp_2111_;
}
v_resetjp_2111_:
{
uint8_t v___x_2114_; lean_object* v___y_2115_; uint8_t v___y_2116_; 
v___x_2114_ = 0;
lean_inc(v_n_2098_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaBoundedTelescope(v_a_2110_, v_n_2098_, v___x_2114_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
lean_object* v_fst_2117_; lean_object* v_snd_2118_; lean_object* v___x_2120_; uint8_t v_isShared_2121_; uint8_t v_isSharedCheck_2185_; 
v_fst_2117_ = lean_ctor_get(v___y_2115_, 0);
v_snd_2118_ = lean_ctor_get(v___y_2115_, 1);
v_isSharedCheck_2185_ = !lean_is_exclusive(v___y_2115_);
if (v_isSharedCheck_2185_ == 0)
{
v___x_2120_ = v___y_2115_;
v_isShared_2121_ = v_isSharedCheck_2185_;
goto v_resetjp_2119_;
}
else
{
lean_inc(v_snd_2118_);
lean_inc(v_fst_2117_);
lean_dec(v___y_2115_);
v___x_2120_ = lean_box(0);
v_isShared_2121_ = v_isSharedCheck_2185_;
goto v_resetjp_2119_;
}
v_resetjp_2119_:
{
lean_object* v___y_2123_; lean_object* v_snd_2132_; lean_object* v___x_2134_; uint8_t v_isShared_2135_; uint8_t v_isSharedCheck_2183_; 
v_snd_2132_ = lean_ctor_get(v_snd_2118_, 1);
v_isSharedCheck_2183_ = !lean_is_exclusive(v_snd_2118_);
if (v_isSharedCheck_2183_ == 0)
{
lean_object* v_unused_2184_; 
v_unused_2184_ = lean_ctor_get(v_snd_2118_, 0);
lean_dec(v_unused_2184_);
v___x_2134_ = v_snd_2118_;
v_isShared_2135_ = v_isSharedCheck_2183_;
goto v_resetjp_2133_;
}
else
{
lean_inc(v_snd_2132_);
lean_dec(v_snd_2118_);
v___x_2134_ = lean_box(0);
v_isShared_2135_ = v_isSharedCheck_2183_;
goto v_resetjp_2133_;
}
v___jp_2122_:
{
lean_object* v___x_2124_; lean_object* v___y_2125_; uint8_t v___y_2126_; size_t v_sz_2127_; size_t v___x_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v_tag_2131_; 
lean_inc(v_fst_2117_);
v___x_2124_ = l_Lean_Expr_beta(v_e_2097_, v_fst_2117_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_2095_, v___x_2124_, v___y_2123_);
v___y_2125_ = _res.v0;
v___y_2126_ = _res.v1;
}
lean_dec(v___y_2125_);
v_sz_2127_ = lean_array_size(v_fst_2117_);
v___x_2128_ = ((size_t)0ULL);
v___x_2129_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_MVarId_applyN_spec__0(v_sz_2127_, v___x_2128_, v_fst_2117_);
v___x_2130_ = lean_array_to_list(v___x_2129_);
v_tag_2131_ = 0;
struct lean_results_1 _res = {v___x_2130_, v_tag_2131_};
return _res;
}
v_resetjp_2133_:
{
lean_object* v___y_2137_; lean_object* v___y_2138_; lean_object* v___y_2139_; lean_object* v___y_2140_; lean_object* v___x_2169_; uint8_t v___x_2170_; 
v___x_2169_ = lean_array_get_size(v_fst_2117_);
v___x_2170_ = lean_nat_dec_eq(v___x_2169_, v_n_2098_);
if (v___x_2170_ == 0)
{
lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___y_2180_; uint8_t v___y_2181_; uint8_t v_tag_2182_; 
lean_del_object(v___x_2134_);
lean_del_object(v___x_2120_);
lean_dec(v_fst_2117_);
lean_del_object(v___x_2112_);
lean_dec(v___y_2107_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v___x_2171_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__9, &l_Lean_MVarId_applyN___lam__0___closed__9_once, _init_l_Lean_MVarId_applyN___lam__0___closed__9);
v___x_2172_ = l_Nat_reprFast(v_n_2098_);
lean_dec(v_n_2098_);
v___x_2173_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2172_);
v___x_2174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2173_);
v___x_2175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2171_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
v___x_2176_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__11, &l_Lean_MVarId_applyN___lam__0___closed__11_once, _init_l_Lean_MVarId_applyN___lam__0___closed__11);
v___x_2177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = l_Lean_indentExpr(v_snd_2132_);
v___x_2179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2179_, 0, v___x_2177_);
lean_ctor_set(v___x_2179_, 1, v___x_2178_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2179_, v___y_2100_, v___y_2101_, v___y_2102_, v___y_2103_);
v___y_2180_ = _res.v0;
v___y_2181_ = _res.v1;
}
v_tag_2182_ = 1;
struct lean_results_1 _res = {v___y_2180_, v_tag_2182_};
return _res;
}
else
{
v___y_2137_ = v___y_2100_;
v___y_2138_ = v___y_2101_;
v___y_2139_ = v___y_2102_;
v___y_2140_ = v___y_2103_;
goto v___jp_2136_;
}
v___jp_2136_:
{
lean_object* v___y_2141_; uint8_t v___y_2142_; 
lean_inc(v___y_2107_);
lean_inc(v_snd_2132_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_isDefEqApply(v_useApproxDefEq_2099_, v_snd_2132_, v___y_2107_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
v___y_2141_ = _res.v0;
v___y_2142_ = _res.v1;
}
if (v___y_2142_ == 0)
{
uint8_t v___x_2143_; 
v___x_2143_ = lean_unbox(v___y_2141_);
lean_dec(v___y_2141_);
if (v___x_2143_ == 0)
{
lean_object* v___x_2144_; lean_object* v___x_2145_; lean_object* v___x_2147_; 
lean_dec(v_fst_2117_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v___x_2144_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__1, &l_Lean_MVarId_applyN___lam__0___closed__1_once, _init_l_Lean_MVarId_applyN___lam__0___closed__1);
v___x_2145_ = l_Lean_indentExpr(v___y_2107_);
if (v_isShared_2135_ == 0)
{
lean_ctor_set_tag(v___x_2134_, 8);
lean_ctor_set(v___x_2134_, 1, v___x_2145_);
lean_ctor_set(v___x_2134_, 0, v___x_2144_);
v___x_2147_ = v___x_2134_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2167_, 1, v___x_2145_);
v___x_2147_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
lean_object* v___x_2148_; lean_object* v___x_2150_; 
v___x_2148_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__3, &l_Lean_MVarId_applyN___lam__0___closed__3_once, _init_l_Lean_MVarId_applyN___lam__0___closed__3);
if (v_isShared_2121_ == 0)
{
lean_ctor_set_tag(v___x_2120_, 8);
lean_ctor_set(v___x_2120_, 1, v___x_2148_);
lean_ctor_set(v___x_2120_, 0, v___x_2147_);
v___x_2150_ = v___x_2120_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___x_2147_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v___x_2148_);
v___x_2150_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2149_;
}
v_reusejp_2149_:
{
lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2157_; 
v___x_2151_ = l_Lean_indentExpr(v_snd_2132_);
v___x_2152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2152_, 0, v___x_2150_);
lean_ctor_set(v___x_2152_, 1, v___x_2151_);
v___x_2153_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__5, &l_Lean_MVarId_applyN___lam__0___closed__5_once, _init_l_Lean_MVarId_applyN___lam__0___closed__5);
v___x_2154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2154_, 0, v___x_2152_);
lean_ctor_set(v___x_2154_, 1, v___x_2153_);
v___x_2155_ = l_Nat_reprFast(v_n_2098_);
lean_dec(v_n_2098_);
if (v_isShared_2113_ == 0)
{
lean_ctor_set_tag(v___x_2112_, 3);
lean_ctor_set(v___x_2112_, 0, v___x_2155_);
v___x_2157_ = v___x_2112_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2165_; 
v_reuseFailAlloc_2165_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2165_, 0, v___x_2155_);
v___x_2157_ = v_reuseFailAlloc_2165_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___y_2162_; uint8_t v___y_2163_; uint8_t v_tag_2164_; 
v___x_2158_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2157_);
v___x_2159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2159_, 0, v___x_2154_);
lean_ctor_set(v___x_2159_, 1, v___x_2158_);
v___x_2160_ = lean_obj_once(&l_Lean_MVarId_applyN___lam__0___closed__7, &l_Lean_MVarId_applyN___lam__0___closed__7_once, _init_l_Lean_MVarId_applyN___lam__0___closed__7);
v___x_2161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2161_, 0, v___x_2159_);
lean_ctor_set(v___x_2161_, 1, v___x_2160_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2161_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
v___y_2162_ = _res.v0;
v___y_2163_ = _res.v1;
}
v_tag_2164_ = 1;
struct lean_results_1 _res = {v___y_2162_, v_tag_2164_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_2134_);
lean_dec(v_snd_2132_);
lean_del_object(v___x_2120_);
lean_del_object(v___x_2112_);
lean_dec(v___y_2107_);
lean_dec(v_n_2098_);
v___y_2123_ = v___y_2138_;
goto v___jp_2122_;
}
}
else
{
uint8_t v_tag_2168_; 
lean_del_object(v___x_2134_);
lean_dec(v_snd_2132_);
lean_del_object(v___x_2120_);
lean_dec(v_fst_2117_);
lean_del_object(v___x_2112_);
lean_dec(v___y_2107_);
lean_dec(v_n_2098_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v_tag_2168_ = 1;
struct lean_results_1 _res = {v___y_2141_, v_tag_2168_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2186_; 
lean_del_object(v___x_2112_);
lean_dec(v___y_2107_);
lean_dec(v_n_2098_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v_tag_2186_ = 1;
struct lean_results_1 _res = {v___y_2115_, v_tag_2186_};
return _res;
}
}
}
else
{
lean_object* v_a_2188_; uint8_t v_tag_2189_; 
lean_dec(v___y_2107_);
lean_dec(v_n_2098_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v_a_2188_ = lean_ctor_get(v___x_2109_, 0);
lean_inc(v_a_2188_);
lean_dec_ref_known(v___x_2109_, 1);
v_tag_2189_ = 1;
struct lean_results_1 _res = {v_a_2188_, v_tag_2189_};
return _res;
}
}
else
{
uint8_t v_tag_2190_; 
lean_dec(v_n_2098_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v_tag_2190_ = 1;
struct lean_results_1 _res = {v___y_2107_, v_tag_2190_};
return _res;
}
}
else
{
uint8_t v_tag_2191_; 
lean_dec(v_n_2098_);
lean_dec_ref(v_e_2097_);
lean_dec(v_mvarId_2095_);
v_tag_2191_ = 1;
struct lean_results_1 _res = {v___y_2105_, v_tag_2191_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyN___lam__0___boxed(lean_object* v_mvarId_2192_, lean_object* v___x_2193_, lean_object* v_e_2194_, lean_object* v_n_2195_, lean_object* v_useApproxDefEq_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_){
_start:
{
uint8_t v_useApproxDefEq_boxed_2202_; lean_object* v_res_2203_; 
v_useApproxDefEq_boxed_2202_ = lean_unbox(v_useApproxDefEq_2196_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyN___lam__0(v_mvarId_2192_, v___x_2193_, v_e_2194_, v_n_2195_, v_useApproxDefEq_boxed_2202_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_);
v_res_2203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2203_, 0, _res.v0);
}
lean_dec(v___y_2200_);
lean_dec_ref(v___y_2199_);
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
return v_res_2203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyN(lean_object* v_mvarId_2204_, lean_object* v_e_2205_, lean_object* v_n_2206_, uint8_t v_useApproxDefEq_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___f_2215_; 
v___x_2213_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_throwApplyError___redArg___closed__7));
v___x_2214_ = lean_box(v_useApproxDefEq_2207_);
lean_inc(v_mvarId_2204_);
v___f_2215_ = lean_alloc_closure((void*)(l_Lean_MVarId_applyN___lam__0___boxed), 10, 5);
lean_closure_set(v___f_2215_, 0, v_mvarId_2204_);
lean_closure_set(v___f_2215_, 1, v___x_2213_);
lean_closure_set(v___f_2215_, 2, v_e_2205_);
lean_closure_set(v___f_2215_, 3, v_n_2206_);
lean_closure_set(v___f_2215_, 4, v___x_2214_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_2204_, v___f_2215_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyN___boxed(lean_object* v_mvarId_2218_, lean_object* v_e_2219_, lean_object* v_n_2220_, lean_object* v_useApproxDefEq_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_){
_start:
{
uint8_t v_useApproxDefEq_boxed_2227_; lean_object* v_res_2228_; 
v_useApproxDefEq_boxed_2227_ = lean_unbox(v_useApproxDefEq_2221_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyN(v_mvarId_2218_, v_e_2219_, v_n_2220_, v_useApproxDefEq_boxed_2227_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_);
v_res_2228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2228_, 0, _res.v0);
}
lean_dec(v_a_2225_);
lean_dec_ref(v_a_2224_);
lean_dec(v_a_2223_);
lean_dec_ref(v_a_2222_);
return v_res_2228_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1(lean_object* v_00_u03b1_2229_, lean_object* v_msg_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
return l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v_msg_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___boxed(lean_object* v_00_u03b1_2238_, lean_object* v_msg_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_){
_start:
{
lean_object* v_res_2245_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1(v_00_u03b1_2238_, v_msg_2239_, v___y_2240_, v___y_2241_, v___y_2242_, v___y_2243_);
v_res_2245_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2245_, 0, _res.v0);
}
lean_dec(v___y_2243_);
lean_dec_ref(v___y_2242_);
lean_dec(v___y_2241_);
lean_dec_ref(v___y_2240_);
return v_res_2245_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6(void){
_start:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2256_ = lean_box(0);
v___x_2257_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__5));
v___x_2258_ = l_Lean_mkConst(v___x_2257_, v___x_2256_);
return v___x_2258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(lean_object* v_tag_2259_, lean_object* v_type_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_){
_start:
{
lean_object* v___x_2267_; 
v___x_2267_ = lean_whnf(v_type_2260_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
if (lean_ptr_tag(v___x_2267_) == 0)
{
lean_object* v_a_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint8_t v___x_2271_; 
v_a_2268_ = lean_ctor_get(v___x_2267_, 0);
lean_inc(v_a_2268_);
lean_dec_ref_known(v___x_2267_, 1);
v___x_2269_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__1));
v___x_2270_ = lean_unsigned_to_nat(2u);
v___x_2271_ = l_Lean_Expr_isAppOfArity(v_a_2268_, v___x_2269_, v___x_2270_);
if (v___x_2271_ == 0)
{
lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___y_2279_; uint8_t v___y_2280_; 
v___x_2272_ = lean_st_ref_get(v_a_2261_);
v___x_2273_ = lean_array_get_size(v___x_2272_);
lean_dec(v___x_2272_);
v___x_2274_ = lean_unsigned_to_nat(1u);
v___x_2275_ = lean_nat_add(v___x_2273_, v___x_2274_);
v___x_2276_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__3));
v___x_2277_ = lean_name_append_index_after(v___x_2276_, v___x_2275_);
v___x_2278_ = l_Lean_Name_append(v_tag_2259_, v___x_2277_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_a_2268_, v___x_2278_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
v___y_2279_ = _res.v0;
v___y_2280_ = _res.v1;
}
if (v___y_2280_ == 0)
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___x_2284_; uint8_t v_tag_2285_; 
v___x_2281_ = lean_st_ref_take(v_a_2261_);
v___x_2282_ = l_Lean_Expr_mvarId_x21(v___y_2279_);
v___x_2283_ = lean_array_push(v___x_2281_, v___x_2282_);
v___x_2284_ = lean_st_ref_put(v_a_2261_, v___x_2283_);
v_tag_2285_ = 0;
struct lean_results_1 _res = {v___y_2279_, v_tag_2285_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2279_, v___y_2280_};
return _res;
}
}
else
{
lean_object* v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___y_2289_; uint8_t v___y_2290_; 
v___x_2286_ = l_Lean_Expr_appFn_x21(v_a_2268_);
v___x_2287_ = l_Lean_Expr_appArg_x21(v___x_2286_);
lean_dec_ref(v___x_2286_);
v___x_2288_ = l_Lean_Expr_appArg_x21(v_a_2268_);
lean_dec(v_a_2268_);
lean_inc_ref(v___x_2287_);
lean_inc(v_tag_2259_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(v_tag_2259_, v___x_2287_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
v___y_2289_ = _res.v0;
v___y_2290_ = _res.v1;
}
if (v___y_2290_ == 0)
{
lean_object* v___y_2291_; uint8_t v___y_2292_; 
lean_inc_ref(v___x_2288_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(v_tag_2259_, v___x_2288_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
if (v___y_2292_ == 0)
{
lean_object* v___x_2293_; lean_object* v___x_2294_; uint8_t v_tag_2295_; 
v___x_2293_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6, &l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6_once, _init_l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__6);
v___x_2294_ = l_Lean_mkApp4(v___x_2293_, v___x_2287_, v___x_2288_, v___y_2289_, v___y_2291_);
v_tag_2295_ = 0;
struct lean_results_1 _res = {v___x_2294_, v_tag_2295_};
return _res;
}
else
{
lean_dec(v___y_2289_);
lean_dec_ref(v___x_2288_);
lean_dec_ref(v___x_2287_);
struct lean_results_1 _res = {v___y_2291_, v___y_2292_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2288_);
lean_dec_ref(v___x_2287_);
lean_dec(v_tag_2259_);
struct lean_results_1 _res = {v___y_2289_, v___y_2290_};
return _res;
}
}
}
else
{
lean_dec(v_tag_2259_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2267_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2267_);
lean_dec_ref(v___x_2267_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___boxed(lean_object* v_tag_2296_, lean_object* v_type_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_){
_start:
{
lean_object* v_res_2304_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(v_tag_2296_, v_type_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_);
v_res_2304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2304_, 0, _res.v0);
}
lean_dec(v_a_2302_);
lean_dec_ref(v_a_2301_);
lean_dec(v_a_2300_);
lean_dec_ref(v_a_2299_);
lean_dec(v_a_2298_);
return v_res_2304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAndCore___lam__0(lean_object* v_mvarId_2305_, lean_object* v___x_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_, lean_object* v___y_2309_, lean_object* v___y_2310_){
_start:
{
lean_object* v___y_2312_; uint8_t v___y_2313_; 
lean_inc(v_mvarId_2305_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2305_, v___x_2306_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
if (v___y_2313_ == 0)
{
lean_object* v___y_2314_; uint8_t v___y_2315_; 
lean_dec(v___y_2312_);
lean_inc(v_mvarId_2305_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2305_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2314_ = _res.v0;
v___y_2315_ = _res.v1;
}
if (v___y_2315_ == 0)
{
lean_object* v___x_2316_; lean_object* v___x_2317_; uint8_t v___x_2318_; 
v___x_2316_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go___closed__1));
v___x_2317_ = lean_unsigned_to_nat(2u);
v___x_2318_ = l_Lean_Expr_isAppOfArity(v___y_2314_, v___x_2316_, v___x_2317_);
if (v___x_2318_ == 0)
{
lean_object* v___x_2319_; lean_object* v___x_2320_; uint8_t v_tag_2321_; 
lean_dec(v___y_2314_);
v___x_2319_ = lean_box(0);
v___x_2320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2320_, 0, v_mvarId_2305_);
lean_ctor_set(v___x_2320_, 1, v___x_2319_);
v_tag_2321_ = 0;
struct lean_results_1 _res = {v___x_2320_, v_tag_2321_};
return _res;
}
else
{
lean_object* v___y_2322_; uint8_t v___y_2323_; 
lean_inc(v_mvarId_2305_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2305_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
if (v___y_2323_ == 0)
{
lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___y_2326_; uint8_t v___y_2327_; 
v___x_2324_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Apply_0__Lean_Meta_partitionDependentMVars___closed__0));
v___x_2325_ = lean_st_mk_ref(v___x_2324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Apply_0__Lean_MVarId_splitAndCore_go(v___y_2322_, v___y_2314_, v___x_2325_, v___y_2307_, v___y_2308_, v___y_2309_, v___y_2310_);
v___y_2326_ = _res.v0;
v___y_2327_ = _res.v1;
}
if (v___y_2327_ == 0)
{
lean_object* v___x_2328_; lean_object* v___y_2329_; uint8_t v___y_2330_; lean_object* v___x_2331_; uint8_t v_tag_2332_; 
v___x_2328_ = lean_st_ref_get(v___x_2325_);
lean_dec(v___x_2325_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_2305_, v___y_2326_, v___y_2308_);
v___y_2329_ = _res.v0;
v___y_2330_ = _res.v1;
}
lean_dec(v___y_2329_);
v___x_2331_ = lean_array_to_list(v___x_2328_);
v_tag_2332_ = 0;
struct lean_results_1 _res = {v___x_2331_, v_tag_2332_};
return _res;
}
else
{
uint8_t v_tag_2333_; 
lean_dec(v___x_2325_);
lean_dec(v_mvarId_2305_);
v_tag_2333_ = 1;
struct lean_results_1 _res = {v___y_2326_, v_tag_2333_};
return _res;
}
}
else
{
uint8_t v_tag_2334_; 
lean_dec(v___y_2314_);
lean_dec(v_mvarId_2305_);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v___y_2322_, v_tag_2334_};
return _res;
}
}
}
else
{
uint8_t v_tag_2335_; 
lean_dec(v_mvarId_2305_);
v_tag_2335_ = 1;
struct lean_results_1 _res = {v___y_2314_, v_tag_2335_};
return _res;
}
}
else
{
uint8_t v_tag_2336_; 
lean_dec(v_mvarId_2305_);
v_tag_2336_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2336_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAndCore___lam__0___boxed(lean_object* v_mvarId_2337_, lean_object* v___x_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_){
_start:
{
lean_object* v_res_2344_; 
{
struct lean_results_1 _res = l_Lean_MVarId_splitAndCore___lam__0(v_mvarId_2337_, v___x_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v_res_2344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2344_, 0, _res.v0);
}
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
lean_dec(v___y_2340_);
lean_dec_ref(v___y_2339_);
return v_res_2344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAndCore(lean_object* v_mvarId_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_){
_start:
{
lean_object* v___x_2354_; lean_object* v___f_2355_; 
v___x_2354_ = ((lean_object*)(l_Lean_MVarId_splitAndCore___closed__1));
lean_inc(v_mvarId_2348_);
v___f_2355_ = lean_alloc_closure((void*)(l_Lean_MVarId_splitAndCore___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2355_, 0, v_mvarId_2348_);
lean_closure_set(v___f_2355_, 1, v___x_2354_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_2348_, v___f_2355_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAndCore___boxed(lean_object* v_mvarId_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_){
_start:
{
lean_object* v_res_2364_; 
{
struct lean_results_1 _res = l_Lean_MVarId_splitAndCore(v_mvarId_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_);
v_res_2364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2364_, 0, _res.v0);
}
lean_dec(v_a_2362_);
lean_dec_ref(v_a_2361_);
lean_dec(v_a_2360_);
lean_dec_ref(v_a_2359_);
return v_res_2364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_splitAnd(lean_object* v_mvarId_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_){
_start:
{
return l_Lean_MVarId_splitAndCore(v_mvarId_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_splitAnd___boxed(lean_object* v_mvarId_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_){
_start:
{
lean_object* v_res_2379_; 
{
struct lean_results_1 _res = l_Lean_MVarId_splitAnd(v_mvarId_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_);
v_res_2379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2379_, 0, _res.v0);
}
lean_dec(v_a_2377_);
lean_dec_ref(v_a_2376_);
lean_dec(v_a_2375_);
lean_dec_ref(v_a_2374_);
return v_res_2379_;
}
}
static lean_object* _init_l_Lean_MVarId_exfalso___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v___x_2383_ = lean_box(0);
v___x_2384_ = ((lean_object*)(l_Lean_MVarId_exfalso___lam__0___closed__1));
v___x_2385_ = l_Lean_mkConst(v___x_2384_, v___x_2383_);
return v___x_2385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_exfalso___lam__0(lean_object* v_mvarId_2390_, lean_object* v___x_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_){
_start:
{
lean_object* v___y_2397_; uint8_t v___y_2398_; 
lean_inc(v_mvarId_2390_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2390_, v___x_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
if (v___y_2398_ == 0)
{
lean_object* v___y_2399_; uint8_t v___y_2400_; 
lean_dec(v___y_2397_);
lean_inc(v_mvarId_2390_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2390_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
if (v___y_2400_ == 0)
{
lean_object* v___y_2401_; uint8_t v___y_2402_; lean_object* v___y_2403_; uint8_t v___y_2404_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_apply_spec__0___redArg(v___y_2399_, v___y_2393_);
v___y_2401_ = _res.v0;
v___y_2402_ = _res.v1;
}
lean_inc(v___y_2401_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___y_2401_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_object* v___y_2405_; uint8_t v___y_2406_; 
lean_inc(v_mvarId_2390_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2390_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
v___x_2407_ = lean_box(0);
v___x_2408_ = lean_obj_once(&l_Lean_MVarId_exfalso___lam__0___closed__2, &l_Lean_MVarId_exfalso___lam__0___closed__2_once, _init_l_Lean_MVarId_exfalso___lam__0___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2408_, v___y_2405_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___y_2415_; uint8_t v___y_2416_; lean_object* v___x_2417_; uint8_t v_tag_2418_; 
v___x_2411_ = ((lean_object*)(l_Lean_MVarId_exfalso___lam__0___closed__4));
v___x_2412_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2412_, 0, v___y_2403_);
lean_ctor_set(v___x_2412_, 1, v___x_2407_);
v___x_2413_ = l_Lean_mkConst(v___x_2411_, v___x_2412_);
lean_inc(v___y_2409_);
v___x_2414_ = l_Lean_mkAppB(v___x_2413_, v___y_2401_, v___y_2409_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_2390_, v___x_2414_, v___y_2393_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
lean_dec(v___y_2415_);
v___x_2417_ = l_Lean_Expr_mvarId_x21(v___y_2409_);
lean_dec(v___y_2409_);
v_tag_2418_ = 0;
struct lean_results_1 _res = {v___x_2417_, v_tag_2418_};
return _res;
}
else
{
uint8_t v_tag_2419_; 
lean_dec(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_mvarId_2390_);
v_tag_2419_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2419_};
return _res;
}
}
else
{
uint8_t v_tag_2420_; 
lean_dec(v___y_2403_);
lean_dec(v___y_2401_);
lean_dec(v_mvarId_2390_);
v_tag_2420_ = 1;
struct lean_results_1 _res = {v___y_2405_, v_tag_2420_};
return _res;
}
}
else
{
uint8_t v_tag_2421_; 
lean_dec(v___y_2401_);
lean_dec(v_mvarId_2390_);
v_tag_2421_ = 1;
struct lean_results_1 _res = {v___y_2403_, v_tag_2421_};
return _res;
}
}
else
{
uint8_t v_tag_2422_; 
lean_dec(v_mvarId_2390_);
v_tag_2422_ = 1;
struct lean_results_1 _res = {v___y_2399_, v_tag_2422_};
return _res;
}
}
else
{
uint8_t v_tag_2423_; 
lean_dec(v_mvarId_2390_);
v_tag_2423_ = 1;
struct lean_results_1 _res = {v___y_2397_, v_tag_2423_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_exfalso___lam__0___boxed(lean_object* v_mvarId_2424_, lean_object* v___x_2425_, lean_object* v___y_2426_, lean_object* v___y_2427_, lean_object* v___y_2428_, lean_object* v___y_2429_, lean_object* v___y_2430_){
_start:
{
lean_object* v_res_2431_; 
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso___lam__0(v_mvarId_2424_, v___x_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_);
v_res_2431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2431_, 0, _res.v0);
}
lean_dec(v___y_2429_);
lean_dec_ref(v___y_2428_);
lean_dec(v___y_2427_);
lean_dec_ref(v___y_2426_);
return v_res_2431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_exfalso(lean_object* v_mvarId_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_, lean_object* v_a_2439_){
_start:
{
lean_object* v___x_2441_; lean_object* v___f_2442_; 
v___x_2441_ = ((lean_object*)(l_Lean_MVarId_exfalso___closed__1));
lean_inc(v_mvarId_2435_);
v___f_2442_ = lean_alloc_closure((void*)(l_Lean_MVarId_exfalso___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2442_, 0, v_mvarId_2435_);
lean_closure_set(v___f_2442_, 1, v___x_2441_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_2435_, v___f_2442_, v_a_2436_, v_a_2437_, v_a_2438_, v_a_2439_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_exfalso___boxed(lean_object* v_mvarId_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_){
_start:
{
lean_object* v_res_2451_; 
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_mvarId_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_);
v_res_2451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2451_, 0, _res.v0);
}
lean_dec(v_a_2449_);
lean_dec_ref(v_a_2448_);
lean_dec(v_a_2447_);
lean_dec_ref(v_a_2446_);
return v_res_2451_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_nthConstructor___lam__0(lean_object* v_goal_2463_, lean_object* v_name_2464_, lean_object* v_idx_2465_, lean_object* v_expected_x3f_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_){
_start:
{
lean_object* v___y_2477_; uint8_t v___y_2478_; 
lean_inc(v_name_2464_);
lean_inc(v_goal_2463_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_goal_2463_, v_name_2464_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
v___y_2477_ = _res.v0;
v___y_2478_ = _res.v1;
}
if (v___y_2478_ == 0)
{
lean_object* v___y_2479_; uint8_t v___y_2480_; 
lean_dec(v___y_2477_);
lean_inc(v_goal_2463_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_goal_2463_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
v___y_2479_ = _res.v0;
v___y_2480_ = _res.v1;
}
if (v___y_2480_ == 0)
{
lean_object* v___x_2481_; 
v___x_2481_ = l_Lean_Expr_getAppFn(v___y_2479_);
lean_dec(v___y_2479_);
if (lean_ptr_tag(v___x_2481_) == 4)
{
lean_object* v_declName_2482_; lean_object* v_us_2483_; lean_object* v___x_2484_; lean_object* v_env_2485_; uint8_t v___x_2486_; lean_object* v___x_2487_; 
v_declName_2482_ = lean_ctor_get(v___x_2481_, 0);
lean_inc(v_declName_2482_);
v_us_2483_ = lean_ctor_get(v___x_2481_, 1);
lean_inc(v_us_2483_);
lean_dec_ref_known(v___x_2481_, 2);
v___x_2484_ = lean_st_ref_get(v___y_2470_);
v_env_2485_ = lean_ctor_get(v___x_2484_, 0);
lean_inc_ref(v_env_2485_);
lean_dec(v___x_2484_);
v___x_2486_ = 0;
v___x_2487_ = l_Lean_Environment_find_x3f(v_env_2485_, v_declName_2482_, v___x_2486_);
lean_dec(v_declName_2482_);
lean_dec_ref(v_env_2485_);
if (!lean_is_scalar(v___x_2487_))
{
lean_object* v_val_2488_; lean_object* v___x_2490_; uint8_t v_isShared_2491_; uint8_t v_isSharedCheck_2556_; 
v_val_2488_ = lean_ctor_get(v___x_2487_, 0);
v_isSharedCheck_2556_ = !lean_is_exclusive(v___x_2487_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2490_ = v___x_2487_;
v_isShared_2491_ = v_isSharedCheck_2556_;
goto v_resetjp_2489_;
}
else
{
lean_inc(v_val_2488_);
lean_dec(v___x_2487_);
v___x_2490_ = lean_box(0);
v_isShared_2491_ = v_isSharedCheck_2556_;
goto v_resetjp_2489_;
}
v_resetjp_2489_:
{
if (lean_obj_tag(v_val_2488_) == 5)
{
lean_object* v_val_2492_; lean_object* v___x_2494_; uint8_t v_isShared_2495_; uint8_t v_isSharedCheck_2555_; 
v_val_2492_ = lean_ctor_get(v_val_2488_, 0);
v_isSharedCheck_2555_ = !lean_is_exclusive(v_val_2488_);
if (v_isSharedCheck_2555_ == 0)
{
v___x_2494_ = v_val_2488_;
v_isShared_2495_ = v_isSharedCheck_2555_;
goto v_resetjp_2493_;
}
else
{
lean_inc(v_val_2492_);
lean_dec(v_val_2488_);
v___x_2494_ = lean_box(0);
v_isShared_2495_ = v_isSharedCheck_2555_;
goto v_resetjp_2493_;
}
v_resetjp_2493_:
{
lean_object* v___y_2497_; lean_object* v___y_2498_; lean_object* v___y_2499_; lean_object* v___y_2500_; 
if (lean_obj_tag(v_expected_x3f_2466_) == 1)
{
lean_object* v_val_2530_; lean_object* v___x_2532_; uint8_t v_isShared_2533_; uint8_t v_isSharedCheck_2554_; 
v_val_2530_ = lean_ctor_get(v_expected_x3f_2466_, 0);
v_isSharedCheck_2554_ = !lean_is_exclusive(v_expected_x3f_2466_);
if (v_isSharedCheck_2554_ == 0)
{
v___x_2532_ = v_expected_x3f_2466_;
v_isShared_2533_ = v_isSharedCheck_2554_;
goto v_resetjp_2531_;
}
else
{
lean_inc(v_val_2530_);
lean_dec(v_expected_x3f_2466_);
v___x_2532_ = lean_box(0);
v_isShared_2533_ = v_isSharedCheck_2554_;
goto v_resetjp_2531_;
}
v_resetjp_2531_:
{
lean_object* v_ctors_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
v_ctors_2534_ = lean_ctor_get(v_val_2492_, 4);
v___x_2535_ = l_List_lengthTR___redArg(v_ctors_2534_);
v___x_2536_ = lean_nat_dec_eq(v___x_2535_, v_val_2530_);
lean_dec(v___x_2535_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2538_; 
lean_inc(v_goal_2463_);
if (v_isShared_2533_ == 0)
{
lean_ctor_set(v___x_2532_, 0, v_goal_2463_);
v___x_2538_ = v___x_2532_;
goto v_reusejp_2537_;
}
else
{
lean_object* v_reuseFailAlloc_2553_; 
v_reuseFailAlloc_2553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2553_, 0, v_goal_2463_);
v___x_2538_ = v_reuseFailAlloc_2553_;
goto v_reusejp_2537_;
}
v_reusejp_2537_:
{
uint8_t v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___y_2550_; uint8_t v___y_2551_; 
v___x_2539_ = 1;
lean_inc_n(v_name_2464_, 2);
v___x_2540_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2464_, v___x_2539_);
v___x_2541_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__7));
v___x_2542_ = lean_string_append(v___x_2540_, v___x_2541_);
v___x_2543_ = l_Nat_reprFast(v_val_2530_);
lean_dec(v_val_2530_);
v___x_2544_ = lean_string_append(v___x_2542_, v___x_2543_);
lean_dec_ref(v___x_2543_);
v___x_2545_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__6));
v___x_2546_ = lean_string_append(v___x_2544_, v___x_2545_);
v___x_2547_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2547_, 0, v___x_2546_);
v___x_2548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2548_, 0, v___x_2547_);
v___x_2549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2548_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_name_2464_, v___x_2538_, v___x_2549_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
v___y_2550_ = _res.v0;
v___y_2551_ = _res.v1;
}
lean_dec_ref_known(v___x_2549_, 1);
if (v___y_2551_ == 0)
{
lean_dec(v___y_2550_);
v___y_2497_ = v___y_2467_;
v___y_2498_ = v___y_2468_;
v___y_2499_ = v___y_2469_;
v___y_2500_ = v___y_2470_;
goto v___jp_2496_;
}
else
{
uint8_t v_tag_2552_; 
lean_del_object(v___x_2494_);
lean_dec_ref(v_val_2492_);
lean_del_object(v___x_2490_);
lean_dec(v_us_2483_);
lean_dec(v_idx_2465_);
lean_dec(v_name_2464_);
lean_dec(v_goal_2463_);
v_tag_2552_ = 1;
struct lean_results_1 _res = {v___y_2550_, v_tag_2552_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2532_);
lean_dec(v_val_2530_);
v___y_2497_ = v___y_2467_;
v___y_2498_ = v___y_2468_;
v___y_2499_ = v___y_2469_;
v___y_2500_ = v___y_2470_;
goto v___jp_2496_;
}
}
}
else
{
lean_dec(v_expected_x3f_2466_);
v___y_2497_ = v___y_2467_;
v___y_2498_ = v___y_2468_;
v___y_2499_ = v___y_2469_;
v___y_2500_ = v___y_2470_;
goto v___jp_2496_;
}
v___jp_2496_:
{
lean_object* v_ctors_2501_; lean_object* v___x_2502_; uint8_t v___x_2503_; 
v_ctors_2501_ = lean_ctor_get(v_val_2492_, 4);
lean_inc(v_ctors_2501_);
lean_dec_ref(v_val_2492_);
v___x_2502_ = l_List_lengthTR___redArg(v_ctors_2501_);
v___x_2503_ = lean_nat_dec_lt(v_idx_2465_, v___x_2502_);
if (v___x_2503_ == 0)
{
lean_object* v___x_2505_; 
lean_dec(v_ctors_2501_);
lean_dec(v_us_2483_);
if (v_isShared_2491_ == 0)
{
lean_ctor_set(v___x_2490_, 0, v_goal_2463_);
v___x_2505_ = v___x_2490_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2522_; 
v_reuseFailAlloc_2522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2522_, 0, v_goal_2463_);
v___x_2505_ = v_reuseFailAlloc_2522_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2516_; 
v___x_2506_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__4));
v___x_2507_ = l_Nat_reprFast(v_idx_2465_);
lean_dec(v_idx_2465_);
v___x_2508_ = lean_string_append(v___x_2506_, v___x_2507_);
lean_dec_ref(v___x_2507_);
v___x_2509_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__5));
v___x_2510_ = lean_string_append(v___x_2508_, v___x_2509_);
v___x_2511_ = l_Nat_reprFast(v___x_2502_);
lean_dec(v___x_2502_);
v___x_2512_ = lean_string_append(v___x_2510_, v___x_2511_);
lean_dec_ref(v___x_2511_);
v___x_2513_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__6));
v___x_2514_ = lean_string_append(v___x_2512_, v___x_2513_);
if (v_isShared_2495_ == 0)
{
lean_ctor_set_tag(v___x_2494_, 3);
lean_ctor_set(v___x_2494_, 0, v___x_2514_);
v___x_2516_ = v___x_2494_;
goto v_reusejp_2515_;
}
else
{
lean_object* v_reuseFailAlloc_2521_; 
v_reuseFailAlloc_2521_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2521_, 0, v___x_2514_);
v___x_2516_ = v_reuseFailAlloc_2521_;
goto v_reusejp_2515_;
}
v_reusejp_2515_:
{
lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___y_2519_; uint8_t v___y_2520_; 
v___x_2517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2517_, 0, v___x_2516_);
v___x_2518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2518_, 0, v___x_2517_);
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_name_2464_, v___x_2505_, v___x_2518_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
v___y_2519_ = _res.v0;
v___y_2520_ = _res.v1;
}
lean_dec_ref_known(v___x_2518_, 1);
struct lean_results_1 _res = {v___y_2519_, v___y_2520_};
return _res;
}
}
}
else
{
lean_object* v___x_2523_; lean_object* v___x_2524_; uint8_t v___x_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; 
lean_dec(v___x_2502_);
lean_del_object(v___x_2494_);
lean_del_object(v___x_2490_);
lean_dec(v_name_2464_);
v___x_2523_ = l_List_get___redArg(v_ctors_2501_, v_idx_2465_);
lean_dec(v_ctors_2501_);
v___x_2524_ = l_Lean_mkConst(v___x_2523_, v_us_2483_);
v___x_2525_ = 0;
v___x_2526_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2526_, 0, v___x_2525_);
lean_ctor_set_uint8(v___x_2526_, 1, v___x_2503_);
lean_ctor_set_uint8(v___x_2526_, 2, v___x_2486_);
lean_ctor_set_uint8(v___x_2526_, 3, v___x_2503_);
v___x_2527_ = lean_box(0);
return l_Lean_MVarId_apply(v_goal_2463_, v___x_2524_, v___x_2526_, v___x_2527_, v___y_2497_, v___y_2498_, v___y_2499_, v___y_2500_);
}
}
}
}
else
{
lean_del_object(v___x_2490_);
lean_dec(v_val_2488_);
lean_dec(v_us_2483_);
lean_dec(v_expected_x3f_2466_);
lean_dec(v_idx_2465_);
goto v___jp_2472_;
}
}
}
else
{
lean_dec(v_us_2483_);
lean_dec(v_expected_x3f_2466_);
lean_dec(v_idx_2465_);
goto v___jp_2472_;
}
}
else
{
lean_dec_ref(v___x_2481_);
lean_dec(v_expected_x3f_2466_);
lean_dec(v_idx_2465_);
goto v___jp_2472_;
}
}
else
{
uint8_t v_tag_2557_; 
lean_dec(v_expected_x3f_2466_);
lean_dec(v_idx_2465_);
lean_dec(v_name_2464_);
lean_dec(v_goal_2463_);
v_tag_2557_ = 1;
struct lean_results_1 _res = {v___y_2479_, v_tag_2557_};
return _res;
}
}
else
{
uint8_t v_tag_2558_; 
lean_dec(v_expected_x3f_2466_);
lean_dec(v_idx_2465_);
lean_dec(v_name_2464_);
lean_dec(v_goal_2463_);
v_tag_2558_ = 1;
struct lean_results_1 _res = {v___y_2477_, v_tag_2558_};
return _res;
}
v___jp_2472_:
{
lean_object* v___x_2473_; lean_object* v___x_2474_; 
v___x_2473_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2473_, 0, v_goal_2463_);
v___x_2474_ = ((lean_object*)(l_Lean_MVarId_nthConstructor___lam__0___closed__3));
return l_Lean_Meta_throwTacticEx___redArg(v_name_2464_, v___x_2473_, v___x_2474_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_nthConstructor___lam__0___boxed(lean_object* v_goal_2559_, lean_object* v_name_2560_, lean_object* v_idx_2561_, lean_object* v_expected_x3f_2562_, lean_object* v___y_2563_, lean_object* v___y_2564_, lean_object* v___y_2565_, lean_object* v___y_2566_, lean_object* v___y_2567_){
_start:
{
lean_object* v_res_2568_; 
{
struct lean_results_1 _res = l_Lean_MVarId_nthConstructor___lam__0(v_goal_2559_, v_name_2560_, v_idx_2561_, v_expected_x3f_2562_, v___y_2563_, v___y_2564_, v___y_2565_, v___y_2566_);
v_res_2568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2568_, 0, _res.v0);
}
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
lean_dec(v___y_2564_);
lean_dec_ref(v___y_2563_);
return v_res_2568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_nthConstructor(lean_object* v_name_2569_, lean_object* v_idx_2570_, lean_object* v_expected_x3f_2571_, lean_object* v_goal_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v___f_2578_; 
lean_inc(v_goal_2572_);
v___f_2578_ = lean_alloc_closure((void*)(l_Lean_MVarId_nthConstructor___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2578_, 0, v_goal_2572_);
lean_closure_set(v___f_2578_, 1, v_name_2569_);
lean_closure_set(v___f_2578_, 2, v_idx_2570_);
lean_closure_set(v___f_2578_, 3, v_expected_x3f_2571_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_goal_2572_, v___f_2578_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_nthConstructor___boxed(lean_object* v_name_2581_, lean_object* v_idx_2582_, lean_object* v_expected_x3f_2583_, lean_object* v_goal_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_, lean_object* v_a_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_){
_start:
{
lean_object* v_res_2590_; 
{
struct lean_results_1 _res = l_Lean_MVarId_nthConstructor(v_name_2581_, v_idx_2582_, v_expected_x3f_2583_, v_goal_2584_, v_a_2585_, v_a_2586_, v_a_2587_, v_a_2588_);
v_res_2590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2590_, 0, _res.v0);
}
lean_dec(v_a_2588_);
lean_dec_ref(v_a_2587_);
lean_dec(v_a_2586_);
lean_dec_ref(v_a_2585_);
return v_res_2590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(lean_object* v_x_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_, lean_object* v___y_2594_, lean_object* v___y_2595_){
_start:
{
lean_object* v___y_2597_; uint8_t v___y_2598_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_2593_, v___y_2595_);
v___y_2597_ = _res.v0;
v___y_2598_ = _res.v1;
}
if (v___y_2598_ == 0)
{
lean_object* v___x_2599_; 
lean_inc(v___y_2595_);
lean_inc_ref(v___y_2594_);
lean_inc(v___y_2593_);
lean_inc_ref(v___y_2592_);
v___x_2599_ = lean_apply_5(v_x_2591_, v___y_2592_, v___y_2593_, v___y_2594_, v___y_2595_, lean_box(0));
if (lean_ptr_tag(v___x_2599_) == 0)
{
lean_object* v_a_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2608_; 
lean_dec(v___y_2597_);
v_a_2600_ = lean_ctor_get(v___x_2599_, 0);
v_isSharedCheck_2608_ = !lean_is_exclusive(v___x_2599_);
if (v_isSharedCheck_2608_ == 0)
{
v___x_2602_ = v___x_2599_;
v_isShared_2603_ = v_isSharedCheck_2608_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_a_2600_);
lean_dec(v___x_2599_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2608_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2605_; 
if (v_isShared_2603_ == 0)
{
lean_ctor_set_tag(v___x_2602_, 1);
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v_a_2600_);
v___x_2605_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
uint8_t v_tag_2606_; 
v_tag_2606_ = 0;
struct lean_results_1 _res = {v___x_2605_, v_tag_2606_};
return _res;
}
}
}
else
{
lean_object* v_a_2609_; uint8_t v___x_2610_; 
v_a_2609_ = lean_ctor_get(v___x_2599_, 0);
lean_inc(v_a_2609_);
lean_dec_ref_known(v___x_2599_, 1);
v___x_2610_ = l_Lean_Exception_isInterrupt(v_a_2609_);
if (v___x_2610_ == 0)
{
uint8_t v___x_2611_; 
lean_inc(v_a_2609_);
v___x_2611_ = l_Lean_Exception_isRuntime(v_a_2609_);
if (v___x_2611_ == 0)
{
lean_object* v___y_2612_; uint8_t v___y_2613_; 
lean_dec(v_a_2609_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2597_, v___y_2593_, v___y_2595_);
v___y_2612_ = _res.v0;
v___y_2613_ = _res.v1;
}
if (v___y_2613_ == 0)
{
lean_object* v___x_2614_; uint8_t v_tag_2615_; 
lean_dec(v___y_2612_);
v___x_2614_ = lean_box(0);
v_tag_2615_ = 0;
struct lean_results_1 _res = {v___x_2614_, v_tag_2615_};
return _res;
}
else
{
uint8_t v_tag_2616_; 
v_tag_2616_ = 1;
struct lean_results_1 _res = {v___y_2612_, v_tag_2616_};
return _res;
}
}
else
{
uint8_t v_tag_2617_; 
lean_dec(v___y_2597_);
v_tag_2617_ = 1;
struct lean_results_1 _res = {v_a_2609_, v_tag_2617_};
return _res;
}
}
else
{
uint8_t v_tag_2618_; 
lean_dec(v___y_2597_);
v_tag_2618_ = 1;
struct lean_results_1 _res = {v_a_2609_, v_tag_2618_};
return _res;
}
}
}
else
{
uint8_t v_tag_2619_; 
lean_dec_ref(v_x_2591_);
v_tag_2619_ = 1;
struct lean_results_1 _res = {v___y_2597_, v_tag_2619_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg___boxed(lean_object* v_x_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v_res_2626_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(v_x_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v_res_2626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2626_, 0, _res.v0);
}
lean_dec(v___y_2624_);
lean_dec_ref(v___y_2623_);
lean_dec(v___y_2622_);
lean_dec_ref(v___y_2621_);
return v_res_2626_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0(lean_object* v_00_u03b1_2627_, lean_object* v_x_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(v_x_2628_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___boxed(lean_object* v_00_u03b1_2636_, lean_object* v_x_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_){
_start:
{
lean_object* v_res_2643_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0(v_00_u03b1_2636_, v_x_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_);
v_res_2643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2643_, 0, _res.v0);
}
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
return v_res_2643_;
}
}
static lean_object* _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2645_; lean_object* v___x_2646_; 
v___x_2645_ = ((lean_object*)(l_Lean_MVarId_iffOfEq___lam__0___closed__0));
v___x_2646_ = l_Lean_stringToMessageData(v___x_2645_);
return v___x_2646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_iffOfEq___lam__0(lean_object* v_mvarId_2647_, lean_object* v___x_2648_, lean_object* v___x_2649_, lean_object* v___x_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v___y_2660_; uint8_t v___y_2661_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_2647_, v___x_2648_, v___x_2649_, v___x_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v___y_2660_ = _res.v0;
v___y_2661_ = _res.v1;
}
if (v___y_2661_ == 0)
{
if (lean_obj_tag(v___y_2660_) == 1)
{
lean_object* v_tail_2662_; 
v_tail_2662_ = lean_ctor_get(v___y_2660_, 1);
if (lean_obj_tag(v_tail_2662_) == 0)
{
lean_object* v_head_2663_; uint8_t v_tag_2664_; 
v_head_2663_ = lean_ctor_get(v___y_2660_, 0);
lean_inc(v_head_2663_);
lean_dec_ref_known(v___y_2660_, 2);
v_tag_2664_ = 0;
struct lean_results_1 _res = {v_head_2663_, v_tag_2664_};
return _res;
}
else
{
lean_dec_ref_known(v___y_2660_, 2);
goto v___jp_2656_;
}
}
else
{
lean_dec(v___y_2660_);
goto v___jp_2656_;
}
}
else
{
uint8_t v_tag_2665_; 
v_tag_2665_ = 1;
struct lean_results_1 _res = {v___y_2660_, v_tag_2665_};
return _res;
}
v___jp_2656_:
{
lean_object* v___x_2657_; 
v___x_2657_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2657_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_iffOfEq___lam__0___boxed(lean_object* v_mvarId_2666_, lean_object* v___x_2667_, lean_object* v___x_2668_, lean_object* v___x_2669_, lean_object* v___y_2670_, lean_object* v___y_2671_, lean_object* v___y_2672_, lean_object* v___y_2673_, lean_object* v___y_2674_){
_start:
{
lean_object* v_res_2675_; 
{
struct lean_results_1 _res = l_Lean_MVarId_iffOfEq___lam__0(v_mvarId_2666_, v___x_2667_, v___x_2668_, v___x_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
v_res_2675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2675_, 0, _res.v0);
}
lean_dec(v___y_2673_);
lean_dec_ref(v___y_2672_);
lean_dec(v___y_2671_);
lean_dec_ref(v___y_2670_);
return v_res_2675_;
}
}
static lean_object* _init_l_Lean_MVarId_iffOfEq___closed__2(void){
_start:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2679_ = lean_box(0);
v___x_2680_ = ((lean_object*)(l_Lean_MVarId_iffOfEq___closed__1));
v___x_2681_ = l_Lean_mkConst(v___x_2680_, v___x_2679_);
return v___x_2681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_iffOfEq(lean_object* v_mvarId_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_){
_start:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___f_2695_; lean_object* v___y_2696_; uint8_t v___y_2697_; 
v___x_2692_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___closed__2, &l_Lean_MVarId_iffOfEq___closed__2_once, _init_l_Lean_MVarId_iffOfEq___closed__2);
v___x_2693_ = ((lean_object*)(l_Lean_MVarId_iffOfEq___closed__3));
v___x_2694_ = lean_box(0);
lean_inc(v_mvarId_2686_);
v___f_2695_ = lean_alloc_closure((void*)(l_Lean_MVarId_iffOfEq___lam__0___boxed), 9, 4);
lean_closure_set(v___f_2695_, 0, v_mvarId_2686_);
lean_closure_set(v___f_2695_, 1, v___x_2692_);
lean_closure_set(v___f_2695_, 2, v___x_2693_);
lean_closure_set(v___f_2695_, 3, v___x_2694_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(v___f_2695_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_);
v___y_2696_ = _res.v0;
v___y_2697_ = _res.v1;
}
if (v___y_2697_ == 0)
{
if (!lean_is_scalar(v___y_2696_))
{
lean_object* v_val_2699_; uint8_t v_tag_2700_; 
lean_dec(v_mvarId_2686_);
v_val_2699_ = lean_ctor_get(v___y_2696_, 0);
lean_inc(v_val_2699_);
lean_dec_ref_known(v___y_2696_, 1);
v_tag_2700_ = 0;
struct lean_results_1 _res = {v_val_2699_, v_tag_2700_};
return _res;
}
else
{
uint8_t v_tag_2698_; 
v_tag_2698_ = 0;
struct lean_results_1 _res = {v_mvarId_2686_, v_tag_2698_};
return _res;
}
}
else
{
uint8_t v_tag_2701_; 
lean_dec(v_mvarId_2686_);
v_tag_2701_ = 1;
struct lean_results_1 _res = {v___y_2696_, v_tag_2701_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_iffOfEq___boxed(lean_object* v_mvarId_2702_, lean_object* v_a_2703_, lean_object* v_a_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_){
_start:
{
lean_object* v_res_2708_; 
{
struct lean_results_1 _res = l_Lean_MVarId_iffOfEq(v_mvarId_2702_, v_a_2703_, v_a_2704_, v_a_2705_, v_a_2706_);
v_res_2708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2708_, 0, _res.v0);
}
lean_dec(v_a_2706_);
lean_dec_ref(v_a_2705_);
lean_dec(v_a_2704_);
lean_dec_ref(v_a_2703_);
return v_res_2708_;
}
}
static lean_object* _init_l_Lean_MVarId_propext___lam__0___closed__2(void){
_start:
{
lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2712_ = lean_box(0);
v___x_2713_ = ((lean_object*)(l_Lean_MVarId_propext___lam__0___closed__1));
v___x_2714_ = l_Lean_mkConst(v___x_2713_, v___x_2712_);
return v___x_2714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_propext___lam__0(lean_object* v_mvarId_2718_, uint8_t v___x_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_){
_start:
{
lean_object* v___y_2726_; lean_object* v___y_2727_; lean_object* v___y_2728_; lean_object* v___y_2729_; uint8_t v___y_2734_; lean_object* v___y_2747_; lean_object* v___x_2767_; uint8_t v_transparency_2768_; uint8_t v___x_2769_; 
v___x_2767_ = l_Lean_Meta_Context_config(v___y_2720_);
v_transparency_2768_ = lean_ctor_get_uint8(v___x_2767_, 9);
lean_dec_ref(v___x_2767_);
v___x_2769_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2768_, v___x_2719_);
if (v___x_2769_ == 0)
{
lean_object* v_keyedConfig_2770_; uint8_t v_trackZetaDelta_2771_; lean_object* v_zetaDeltaSet_2772_; lean_object* v_lctx_2773_; lean_object* v_localInstances_2774_; lean_object* v_defEqCtx_x3f_2775_; lean_object* v_synthPendingDepth_2776_; lean_object* v_customCanUnfoldPredicate_x3f_2777_; uint8_t v_univApprox_2778_; uint8_t v_inTypeClassResolution_2779_; uint8_t v_cacheInferType_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; lean_object* v___x_2783_; 
v_keyedConfig_2770_ = lean_ctor_get(v___y_2720_, 0);
v_trackZetaDelta_2771_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*7);
v_zetaDeltaSet_2772_ = lean_ctor_get(v___y_2720_, 1);
v_lctx_2773_ = lean_ctor_get(v___y_2720_, 2);
v_localInstances_2774_ = lean_ctor_get(v___y_2720_, 3);
v_defEqCtx_x3f_2775_ = lean_ctor_get(v___y_2720_, 4);
v_synthPendingDepth_2776_ = lean_ctor_get(v___y_2720_, 5);
v_customCanUnfoldPredicate_x3f_2777_ = lean_ctor_get(v___y_2720_, 6);
v_univApprox_2778_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2779_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*7 + 2);
v_cacheInferType_2780_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2770_);
v___x_2781_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2719_, v_keyedConfig_2770_);
lean_inc(v_customCanUnfoldPredicate_x3f_2777_);
lean_inc(v_synthPendingDepth_2776_);
lean_inc(v_defEqCtx_x3f_2775_);
lean_inc_ref(v_localInstances_2774_);
lean_inc_ref(v_lctx_2773_);
lean_inc(v_zetaDeltaSet_2772_);
v___x_2782_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2782_, 0, v___x_2781_);
lean_ctor_set(v___x_2782_, 1, v_zetaDeltaSet_2772_);
lean_ctor_set(v___x_2782_, 2, v_lctx_2773_);
lean_ctor_set(v___x_2782_, 3, v_localInstances_2774_);
lean_ctor_set(v___x_2782_, 4, v_defEqCtx_x3f_2775_);
lean_ctor_set(v___x_2782_, 5, v_synthPendingDepth_2776_);
lean_ctor_set(v___x_2782_, 6, v_customCanUnfoldPredicate_x3f_2777_);
lean_ctor_set_uint8(v___x_2782_, sizeof(void*)*7, v_trackZetaDelta_2771_);
lean_ctor_set_uint8(v___x_2782_, sizeof(void*)*7 + 1, v_univApprox_2778_);
lean_ctor_set_uint8(v___x_2782_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2779_);
lean_ctor_set_uint8(v___x_2782_, sizeof(void*)*7 + 3, v_cacheInferType_2780_);
lean_inc(v_mvarId_2718_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2718_, v___x_2782_, v___y_2721_, v___y_2722_, v___y_2723_);
v___x_2783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2783_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2782_, 7);
v___y_2747_ = v___x_2783_;
goto v___jp_2746_;
}
else
{
lean_object* v___x_2784_; 
lean_inc(v_mvarId_2718_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2718_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___x_2784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2784_, 0, _res.v0);
}
v___y_2747_ = v___x_2784_;
goto v___jp_2746_;
}
v___jp_2725_:
{
lean_object* v___x_2730_; lean_object* v___y_2731_; uint8_t v___y_2732_; 
v___x_2730_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2730_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_);
v___y_2731_ = _res.v0;
v___y_2732_ = _res.v1;
}
lean_dec_ref(v___y_2726_);
struct lean_results_1 _res = {v___y_2731_, v___y_2732_};
return _res;
}
v___jp_2733_:
{
lean_object* v___x_2735_; uint8_t v___x_2736_; uint8_t v___x_2737_; lean_object* v___x_2738_; lean_object* v___x_2739_; lean_object* v___y_2740_; uint8_t v___y_2741_; 
v___x_2735_ = lean_obj_once(&l_Lean_MVarId_propext___lam__0___closed__2, &l_Lean_MVarId_propext___lam__0___closed__2_once, _init_l_Lean_MVarId_propext___lam__0___closed__2);
v___x_2736_ = 0;
v___x_2737_ = 0;
v___x_2738_ = lean_alloc_ctor(0, 0, 4);
lean_ctor_set_uint8(v___x_2738_, 0, v___x_2736_);
lean_ctor_set_uint8(v___x_2738_, 1, v___y_2734_);
lean_ctor_set_uint8(v___x_2738_, 2, v___x_2737_);
lean_ctor_set_uint8(v___x_2738_, 3, v___y_2734_);
v___x_2739_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_mvarId_2718_, v___x_2735_, v___x_2738_, v___x_2739_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2740_ = _res.v0;
v___y_2741_ = _res.v1;
}
if (v___y_2741_ == 0)
{
if (lean_obj_tag(v___y_2740_) == 1)
{
lean_object* v_tail_2742_; 
v_tail_2742_ = lean_ctor_get(v___y_2740_, 1);
if (lean_obj_tag(v_tail_2742_) == 0)
{
lean_object* v_head_2743_; uint8_t v_tag_2744_; 
lean_dec_ref(v___y_2720_);
v_head_2743_ = lean_ctor_get(v___y_2740_, 0);
lean_inc(v_head_2743_);
lean_dec_ref_known(v___y_2740_, 2);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v_head_2743_, v_tag_2744_};
return _res;
}
else
{
lean_dec_ref_known(v___y_2740_, 2);
v___y_2726_ = v___y_2720_;
v___y_2727_ = v___y_2721_;
v___y_2728_ = v___y_2722_;
v___y_2729_ = v___y_2723_;
goto v___jp_2725_;
}
}
else
{
lean_dec(v___y_2740_);
v___y_2726_ = v___y_2720_;
v___y_2727_ = v___y_2721_;
v___y_2728_ = v___y_2722_;
v___y_2729_ = v___y_2723_;
goto v___jp_2725_;
}
}
else
{
uint8_t v_tag_2745_; 
lean_dec_ref(v___y_2720_);
v_tag_2745_ = 1;
struct lean_results_1 _res = {v___y_2740_, v_tag_2745_};
return _res;
}
}
v___jp_2746_:
{
if (lean_ptr_tag(v___y_2747_) == 0)
{
lean_object* v_a_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; uint8_t v___x_2751_; 
v_a_2748_ = lean_ctor_get(v___y_2747_, 0);
lean_inc(v_a_2748_);
lean_dec_ref_known(v___y_2747_, 1);
v___x_2749_ = ((lean_object*)(l_Lean_MVarId_propext___lam__0___closed__4));
v___x_2750_ = lean_unsigned_to_nat(3u);
v___x_2751_ = l_Lean_Expr_isAppOfArity(v_a_2748_, v___x_2749_, v___x_2750_);
if (v___x_2751_ == 0)
{
lean_object* v___x_2752_; lean_object* v___y_2753_; uint8_t v___y_2754_; 
lean_dec(v_a_2748_);
lean_dec(v_mvarId_2718_);
v___x_2752_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2752_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2753_ = _res.v0;
v___y_2754_ = _res.v1;
}
lean_dec_ref(v___y_2720_);
struct lean_results_1 _res = {v___y_2753_, v___y_2754_};
return _res;
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___y_2757_; uint8_t v___y_2758_; 
v___x_2755_ = l_Lean_Expr_appFn_x21(v_a_2748_);
lean_dec(v_a_2748_);
v___x_2756_ = l_Lean_Expr_appArg_x21(v___x_2755_);
lean_dec_ref(v___x_2755_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_2756_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2757_ = _res.v0;
v___y_2758_ = _res.v1;
}
if (v___y_2758_ == 0)
{
uint8_t v___x_2759_; 
v___x_2759_ = lean_unbox(v___y_2757_);
lean_dec(v___y_2757_);
if (v___x_2759_ == 0)
{
lean_object* v___x_2760_; lean_object* v___y_2761_; uint8_t v___y_2762_; uint8_t v_tag_2763_; 
lean_dec(v_mvarId_2718_);
v___x_2760_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2760_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
lean_dec_ref(v___y_2720_);
v_tag_2763_ = 1;
struct lean_results_1 _res = {v___y_2761_, v_tag_2763_};
return _res;
}
else
{
v___y_2734_ = v___x_2751_;
goto v___jp_2733_;
}
}
else
{
uint8_t v_tag_2764_; 
lean_dec_ref(v___y_2720_);
lean_dec(v_mvarId_2718_);
v_tag_2764_ = 1;
struct lean_results_1 _res = {v___y_2757_, v_tag_2764_};
return _res;
}
}
}
else
{
lean_object* v_a_2765_; uint8_t v_tag_2766_; 
lean_dec_ref(v___y_2720_);
lean_dec(v_mvarId_2718_);
v_a_2765_ = lean_ctor_get(v___y_2747_, 0);
lean_inc(v_a_2765_);
lean_dec_ref_known(v___y_2747_, 1);
v_tag_2766_ = 1;
struct lean_results_1 _res = {v_a_2765_, v_tag_2766_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_propext___lam__0___boxed(lean_object* v_mvarId_2785_, lean_object* v___x_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_){
_start:
{
uint8_t v___x_2169__boxed_2792_; lean_object* v_res_2793_; 
v___x_2169__boxed_2792_ = lean_unbox(v___x_2786_);
{
struct lean_results_1 _res = l_Lean_MVarId_propext___lam__0(v_mvarId_2785_, v___x_2169__boxed_2792_, v___y_2787_, v___y_2788_, v___y_2789_, v___y_2790_);
v_res_2793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2793_, 0, _res.v0);
}
lean_dec(v___y_2790_);
lean_dec_ref(v___y_2789_);
lean_dec(v___y_2788_);
return v_res_2793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_propext(lean_object* v_mvarId_2794_, lean_object* v_a_2795_, lean_object* v_a_2796_, lean_object* v_a_2797_, lean_object* v_a_2798_){
_start:
{
uint8_t v___x_2800_; lean_object* v___x_2801_; lean_object* v___f_2802_; lean_object* v___y_2803_; uint8_t v___y_2804_; 
v___x_2800_ = 2;
v___x_2801_ = lean_box(v___x_2800_);
lean_inc(v_mvarId_2794_);
v___f_2802_ = lean_alloc_closure((void*)(l_Lean_MVarId_propext___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2802_, 0, v_mvarId_2794_);
lean_closure_set(v___f_2802_, 1, v___x_2801_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(v___f_2802_, v_a_2795_, v_a_2796_, v_a_2797_, v_a_2798_);
v___y_2803_ = _res.v0;
v___y_2804_ = _res.v1;
}
if (v___y_2804_ == 0)
{
if (!lean_is_scalar(v___y_2803_))
{
lean_object* v_val_2806_; uint8_t v_tag_2807_; 
lean_dec(v_mvarId_2794_);
v_val_2806_ = lean_ctor_get(v___y_2803_, 0);
lean_inc(v_val_2806_);
lean_dec_ref_known(v___y_2803_, 1);
v_tag_2807_ = 0;
struct lean_results_1 _res = {v_val_2806_, v_tag_2807_};
return _res;
}
else
{
uint8_t v_tag_2805_; 
v_tag_2805_ = 0;
struct lean_results_1 _res = {v_mvarId_2794_, v_tag_2805_};
return _res;
}
}
else
{
uint8_t v_tag_2808_; 
lean_dec(v_mvarId_2794_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2803_, v_tag_2808_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_propext___boxed(lean_object* v_mvarId_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_){
_start:
{
lean_object* v_res_2815_; 
{
struct lean_results_1 _res = l_Lean_MVarId_propext(v_mvarId_2809_, v_a_2810_, v_a_2811_, v_a_2812_, v_a_2813_);
v_res_2815_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2815_, 0, _res.v0);
}
lean_dec(v_a_2813_);
lean_dec_ref(v_a_2812_);
lean_dec(v_a_2811_);
lean_dec_ref(v_a_2810_);
return v_res_2815_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq___lam__0(lean_object* v_mvarId_2822_, lean_object* v___x_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_){
_start:
{
lean_object* v___y_2830_; lean_object* v___y_2856_; uint8_t v___y_2857_; 
lean_inc(v_mvarId_2822_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2822_, v___x_2823_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_);
v___y_2856_ = _res.v0;
v___y_2857_ = _res.v1;
}
if (v___y_2857_ == 0)
{
lean_object* v___x_2858_; uint8_t v_transparency_2859_; uint8_t v___x_2860_; uint8_t v___x_2861_; 
lean_dec(v___y_2856_);
v___x_2858_ = l_Lean_Meta_Context_config(v___y_2824_);
v_transparency_2859_ = lean_ctor_get_uint8(v___x_2858_, 9);
lean_dec_ref(v___x_2858_);
v___x_2860_ = 2;
v___x_2861_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2859_, v___x_2860_);
if (v___x_2861_ == 0)
{
lean_object* v_keyedConfig_2862_; uint8_t v_trackZetaDelta_2863_; lean_object* v_zetaDeltaSet_2864_; lean_object* v_lctx_2865_; lean_object* v_localInstances_2866_; lean_object* v_defEqCtx_x3f_2867_; lean_object* v_synthPendingDepth_2868_; lean_object* v_customCanUnfoldPredicate_x3f_2869_; uint8_t v_univApprox_2870_; uint8_t v_inTypeClassResolution_2871_; uint8_t v_cacheInferType_2872_; lean_object* v___x_2873_; lean_object* v___x_2874_; lean_object* v___x_2875_; 
v_keyedConfig_2862_ = lean_ctor_get(v___y_2824_, 0);
v_trackZetaDelta_2863_ = lean_ctor_get_uint8(v___y_2824_, sizeof(void*)*7);
v_zetaDeltaSet_2864_ = lean_ctor_get(v___y_2824_, 1);
v_lctx_2865_ = lean_ctor_get(v___y_2824_, 2);
v_localInstances_2866_ = lean_ctor_get(v___y_2824_, 3);
v_defEqCtx_x3f_2867_ = lean_ctor_get(v___y_2824_, 4);
v_synthPendingDepth_2868_ = lean_ctor_get(v___y_2824_, 5);
v_customCanUnfoldPredicate_x3f_2869_ = lean_ctor_get(v___y_2824_, 6);
v_univApprox_2870_ = lean_ctor_get_uint8(v___y_2824_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2871_ = lean_ctor_get_uint8(v___y_2824_, sizeof(void*)*7 + 2);
v_cacheInferType_2872_ = lean_ctor_get_uint8(v___y_2824_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2862_);
v___x_2873_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2860_, v_keyedConfig_2862_);
lean_inc(v_customCanUnfoldPredicate_x3f_2869_);
lean_inc(v_synthPendingDepth_2868_);
lean_inc(v_defEqCtx_x3f_2867_);
lean_inc_ref(v_localInstances_2866_);
lean_inc_ref(v_lctx_2865_);
lean_inc(v_zetaDeltaSet_2864_);
v___x_2874_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2874_, 0, v___x_2873_);
lean_ctor_set(v___x_2874_, 1, v_zetaDeltaSet_2864_);
lean_ctor_set(v___x_2874_, 2, v_lctx_2865_);
lean_ctor_set(v___x_2874_, 3, v_localInstances_2866_);
lean_ctor_set(v___x_2874_, 4, v_defEqCtx_x3f_2867_);
lean_ctor_set(v___x_2874_, 5, v_synthPendingDepth_2868_);
lean_ctor_set(v___x_2874_, 6, v_customCanUnfoldPredicate_x3f_2869_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*7, v_trackZetaDelta_2863_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*7 + 1, v_univApprox_2870_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2871_);
lean_ctor_set_uint8(v___x_2874_, sizeof(void*)*7 + 3, v_cacheInferType_2872_);
lean_inc(v_mvarId_2822_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2822_, v___x_2874_, v___y_2825_, v___y_2826_, v___y_2827_);
v___x_2875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2875_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2874_, 7);
v___y_2830_ = v___x_2875_;
goto v___jp_2829_;
}
else
{
lean_object* v___x_2876_; 
lean_inc(v_mvarId_2822_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2822_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_);
v___x_2876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2876_, 0, _res.v0);
}
v___y_2830_ = v___x_2876_;
goto v___jp_2829_;
}
}
else
{
uint8_t v_tag_2877_; 
lean_dec_ref(v___y_2824_);
lean_dec(v_mvarId_2822_);
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2856_, v_tag_2877_};
return _res;
}
v___jp_2829_:
{
if (lean_ptr_tag(v___y_2830_) == 0)
{
lean_object* v_a_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; uint8_t v___x_2834_; 
v_a_2831_ = lean_ctor_get(v___y_2830_, 0);
lean_inc(v_a_2831_);
lean_dec_ref_known(v___y_2830_, 1);
v___x_2832_ = ((lean_object*)(l_Lean_MVarId_proofIrrelHeq___lam__0___closed__1));
v___x_2833_ = lean_unsigned_to_nat(4u);
v___x_2834_ = l_Lean_Expr_isAppOfArity(v_a_2831_, v___x_2832_, v___x_2833_);
if (v___x_2834_ == 0)
{
lean_object* v___x_2835_; lean_object* v___y_2836_; uint8_t v___y_2837_; 
lean_dec(v_a_2831_);
lean_dec(v_mvarId_2822_);
v___x_2835_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2835_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
lean_dec_ref(v___y_2824_);
struct lean_results_1 _res = {v___y_2836_, v___y_2837_};
return _res;
}
else
{
lean_object* v___x_2838_; lean_object* v___x_2839_; lean_object* v___x_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; lean_object* v___y_2847_; uint8_t v___y_2848_; 
v___x_2838_ = l_Lean_Expr_appFn_x21(v_a_2831_);
v___x_2839_ = l_Lean_Expr_appFn_x21(v___x_2838_);
lean_dec_ref(v___x_2838_);
v___x_2840_ = l_Lean_Expr_appArg_x21(v___x_2839_);
lean_dec_ref(v___x_2839_);
v___x_2841_ = l_Lean_Expr_appArg_x21(v_a_2831_);
lean_dec(v_a_2831_);
v___x_2842_ = ((lean_object*)(l_Lean_MVarId_proofIrrelHeq___lam__0___closed__3));
v___x_2843_ = lean_unsigned_to_nat(2u);
v___x_2844_ = lean_mk_empty_array_with_capacity(v___x_2843_);
v___x_2845_ = lean_array_push(v___x_2844_, v___x_2840_);
v___x_2846_ = lean_array_push(v___x_2845_, v___x_2841_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2842_, v___x_2846_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_);
v___y_2847_ = _res.v0;
v___y_2848_ = _res.v1;
}
lean_dec_ref(v___y_2824_);
if (v___y_2848_ == 0)
{
lean_object* v___y_2849_; uint8_t v___y_2850_; uint8_t v_tag_2851_; lean_object* v___x_2852_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_2822_, v___y_2847_, v___y_2825_);
v___y_2849_ = _res.v0;
v___y_2850_ = _res.v1;
}
lean_dec(v___y_2849_);
v_tag_2851_ = 0;
v___x_2852_ = lean_box(v___x_2834_);
struct lean_results_1 _res = {v___x_2852_, v_tag_2851_};
return _res;
}
else
{
uint8_t v_tag_2853_; 
lean_dec(v_mvarId_2822_);
v_tag_2853_ = 1;
struct lean_results_1 _res = {v___y_2847_, v_tag_2853_};
return _res;
}
}
}
else
{
lean_object* v_a_2854_; uint8_t v_tag_2855_; 
lean_dec_ref(v___y_2824_);
lean_dec(v_mvarId_2822_);
v_a_2854_ = lean_ctor_get(v___y_2830_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v___y_2830_, 1);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v_a_2854_, v_tag_2855_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___lam__0___boxed(lean_object* v_mvarId_2878_, lean_object* v___x_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_){
_start:
{
lean_object* v_res_2885_; 
{
struct lean_results_1 _res = l_Lean_MVarId_proofIrrelHeq___lam__0(v_mvarId_2878_, v___x_2879_, v___y_2880_, v___y_2881_, v___y_2882_, v___y_2883_);
v_res_2885_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2885_, 0, _res.v0);
}
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec(v___y_2881_);
return v_res_2885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq___lam__1(lean_object* v___f_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_){
_start:
{
lean_object* v___y_2892_; uint8_t v___y_2893_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_MVarId_iffOfEq_spec__0___redArg(v___f_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
v___y_2892_ = _res.v0;
v___y_2893_ = _res.v1;
}
if (v___y_2893_ == 0)
{
if (!lean_is_scalar(v___y_2892_))
{
lean_object* v_val_2897_; uint8_t v_tag_2898_; 
v_val_2897_ = lean_ctor_get(v___y_2892_, 0);
lean_inc(v_val_2897_);
lean_dec_ref_known(v___y_2892_, 1);
v_tag_2898_ = 0;
struct lean_results_1 _res = {v_val_2897_, v_tag_2898_};
return _res;
}
else
{
uint8_t v___x_2894_; uint8_t v_tag_2895_; lean_object* v___x_2896_; 
v___x_2894_ = 0;
v_tag_2895_ = 0;
v___x_2896_ = lean_box(v___x_2894_);
struct lean_results_1 _res = {v___x_2896_, v_tag_2895_};
return _res;
}
}
else
{
uint8_t v_tag_2899_; 
v_tag_2899_ = 1;
struct lean_results_1 _res = {v___y_2892_, v_tag_2899_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___lam__1___boxed(lean_object* v___f_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_){
_start:
{
lean_object* v_res_2906_; 
{
struct lean_results_1 _res = l_Lean_MVarId_proofIrrelHeq___lam__1(v___f_2900_, v___y_2901_, v___y_2902_, v___y_2903_, v___y_2904_);
v_res_2906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2906_, 0, _res.v0);
}
lean_dec(v___y_2904_);
lean_dec_ref(v___y_2903_);
lean_dec(v___y_2902_);
lean_dec_ref(v___y_2901_);
return v_res_2906_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_proofIrrelHeq(lean_object* v_mvarId_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_){
_start:
{
lean_object* v___x_2916_; lean_object* v___f_2917_; lean_object* v___f_2918_; 
v___x_2916_ = ((lean_object*)(l_Lean_MVarId_proofIrrelHeq___closed__1));
lean_inc(v_mvarId_2910_);
v___f_2917_ = lean_alloc_closure((void*)(l_Lean_MVarId_proofIrrelHeq___lam__0___boxed), 7, 2);
lean_closure_set(v___f_2917_, 0, v_mvarId_2910_);
lean_closure_set(v___f_2917_, 1, v___x_2916_);
v___f_2918_ = lean_alloc_closure((void*)(l_Lean_MVarId_proofIrrelHeq___lam__1___boxed), 6, 1);
lean_closure_set(v___f_2918_, 0, v___f_2917_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_2910_, v___f_2918_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_proofIrrelHeq___boxed(lean_object* v_mvarId_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_, lean_object* v_a_2925_, lean_object* v_a_2926_){
_start:
{
lean_object* v_res_2927_; 
{
struct lean_results_1 _res = l_Lean_MVarId_proofIrrelHeq(v_mvarId_2921_, v_a_2922_, v_a_2923_, v_a_2924_, v_a_2925_);
v_res_2927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2927_, 0, _res.v0);
}
lean_dec(v_a_2925_);
lean_dec_ref(v_a_2924_);
lean_dec(v_a_2923_);
lean_dec_ref(v_a_2922_);
return v_res_2927_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_subsingletonElim___lam__0(lean_object* v_mvarId_2932_, lean_object* v___x_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_){
_start:
{
lean_object* v___y_2940_; lean_object* v___y_2965_; uint8_t v___y_2966_; 
lean_inc(v_mvarId_2932_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_2932_, v___x_2933_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2965_ = _res.v0;
v___y_2966_ = _res.v1;
}
if (v___y_2966_ == 0)
{
lean_object* v___x_2967_; uint8_t v_transparency_2968_; uint8_t v___x_2969_; uint8_t v___x_2970_; 
lean_dec(v___y_2965_);
v___x_2967_ = l_Lean_Meta_Context_config(v___y_2934_);
v_transparency_2968_ = lean_ctor_get_uint8(v___x_2967_, 9);
lean_dec_ref(v___x_2967_);
v___x_2969_ = 2;
v___x_2970_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2968_, v___x_2969_);
if (v___x_2970_ == 0)
{
lean_object* v_keyedConfig_2971_; uint8_t v_trackZetaDelta_2972_; lean_object* v_zetaDeltaSet_2973_; lean_object* v_lctx_2974_; lean_object* v_localInstances_2975_; lean_object* v_defEqCtx_x3f_2976_; lean_object* v_synthPendingDepth_2977_; lean_object* v_customCanUnfoldPredicate_x3f_2978_; uint8_t v_univApprox_2979_; uint8_t v_inTypeClassResolution_2980_; uint8_t v_cacheInferType_2981_; lean_object* v___x_2982_; lean_object* v___x_2983_; lean_object* v___x_2984_; 
v_keyedConfig_2971_ = lean_ctor_get(v___y_2934_, 0);
v_trackZetaDelta_2972_ = lean_ctor_get_uint8(v___y_2934_, sizeof(void*)*7);
v_zetaDeltaSet_2973_ = lean_ctor_get(v___y_2934_, 1);
v_lctx_2974_ = lean_ctor_get(v___y_2934_, 2);
v_localInstances_2975_ = lean_ctor_get(v___y_2934_, 3);
v_defEqCtx_x3f_2976_ = lean_ctor_get(v___y_2934_, 4);
v_synthPendingDepth_2977_ = lean_ctor_get(v___y_2934_, 5);
v_customCanUnfoldPredicate_x3f_2978_ = lean_ctor_get(v___y_2934_, 6);
v_univApprox_2979_ = lean_ctor_get_uint8(v___y_2934_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2980_ = lean_ctor_get_uint8(v___y_2934_, sizeof(void*)*7 + 2);
v_cacheInferType_2981_ = lean_ctor_get_uint8(v___y_2934_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2971_);
v___x_2982_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2969_, v_keyedConfig_2971_);
lean_inc(v_customCanUnfoldPredicate_x3f_2978_);
lean_inc(v_synthPendingDepth_2977_);
lean_inc(v_defEqCtx_x3f_2976_);
lean_inc_ref(v_localInstances_2975_);
lean_inc_ref(v_lctx_2974_);
lean_inc(v_zetaDeltaSet_2973_);
v___x_2983_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2983_, 0, v___x_2982_);
lean_ctor_set(v___x_2983_, 1, v_zetaDeltaSet_2973_);
lean_ctor_set(v___x_2983_, 2, v_lctx_2974_);
lean_ctor_set(v___x_2983_, 3, v_localInstances_2975_);
lean_ctor_set(v___x_2983_, 4, v_defEqCtx_x3f_2976_);
lean_ctor_set(v___x_2983_, 5, v_synthPendingDepth_2977_);
lean_ctor_set(v___x_2983_, 6, v_customCanUnfoldPredicate_x3f_2978_);
lean_ctor_set_uint8(v___x_2983_, sizeof(void*)*7, v_trackZetaDelta_2972_);
lean_ctor_set_uint8(v___x_2983_, sizeof(void*)*7 + 1, v_univApprox_2979_);
lean_ctor_set_uint8(v___x_2983_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2980_);
lean_ctor_set_uint8(v___x_2983_, sizeof(void*)*7 + 3, v_cacheInferType_2981_);
lean_inc(v_mvarId_2932_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2932_, v___x_2983_, v___y_2935_, v___y_2936_, v___y_2937_);
v___x_2984_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2984_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2983_, 7);
v___y_2940_ = v___x_2984_;
goto v___jp_2939_;
}
else
{
lean_object* v___x_2985_; 
lean_inc(v_mvarId_2932_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_2932_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___x_2985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2985_, 0, _res.v0);
}
v___y_2940_ = v___x_2985_;
goto v___jp_2939_;
}
}
else
{
uint8_t v_tag_2986_; 
lean_dec_ref(v___y_2934_);
lean_dec(v_mvarId_2932_);
v_tag_2986_ = 1;
struct lean_results_1 _res = {v___y_2965_, v_tag_2986_};
return _res;
}
v___jp_2939_:
{
if (lean_ptr_tag(v___y_2940_) == 0)
{
lean_object* v_a_2941_; lean_object* v___x_2942_; lean_object* v___x_2943_; uint8_t v___x_2944_; 
v_a_2941_ = lean_ctor_get(v___y_2940_, 0);
lean_inc(v_a_2941_);
lean_dec_ref_known(v___y_2940_, 1);
v___x_2942_ = ((lean_object*)(l_Lean_MVarId_propext___lam__0___closed__4));
v___x_2943_ = lean_unsigned_to_nat(3u);
v___x_2944_ = l_Lean_Expr_isAppOfArity(v_a_2941_, v___x_2942_, v___x_2943_);
if (v___x_2944_ == 0)
{
lean_object* v___x_2945_; lean_object* v___y_2946_; uint8_t v___y_2947_; 
lean_dec(v_a_2941_);
lean_dec(v_mvarId_2932_);
v___x_2945_ = lean_obj_once(&l_Lean_MVarId_iffOfEq___lam__0___closed__1, &l_Lean_MVarId_iffOfEq___lam__0___closed__1_once, _init_l_Lean_MVarId_iffOfEq___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_MVarId_applyN_spec__1___redArg(v___x_2945_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2946_ = _res.v0;
v___y_2947_ = _res.v1;
}
lean_dec_ref(v___y_2934_);
struct lean_results_1 _res = {v___y_2946_, v___y_2947_};
return _res;
}
else
{
lean_object* v___x_2948_; lean_object* v___x_2949_; lean_object* v___x_2950_; lean_object* v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; lean_object* v___x_2955_; lean_object* v___y_2956_; uint8_t v___y_2957_; 
v___x_2948_ = l_Lean_Expr_appFn_x21(v_a_2941_);
v___x_2949_ = l_Lean_Expr_appArg_x21(v___x_2948_);
lean_dec_ref(v___x_2948_);
v___x_2950_ = l_Lean_Expr_appArg_x21(v_a_2941_);
lean_dec(v_a_2941_);
v___x_2951_ = ((lean_object*)(l_Lean_MVarId_subsingletonElim___lam__0___closed__1));
v___x_2952_ = lean_unsigned_to_nat(2u);
v___x_2953_ = lean_mk_empty_array_with_capacity(v___x_2952_);
v___x_2954_ = lean_array_push(v___x_2953_, v___x_2949_);
v___x_2955_ = lean_array_push(v___x_2954_, v___x_2950_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_2951_, v___x_2955_, v___y_2934_, v___y_2935_, v___y_2936_, v___y_2937_);
v___y_2956_ = _res.v0;
v___y_2957_ = _res.v1;
}
lean_dec_ref(v___y_2934_);
if (v___y_2957_ == 0)
{
lean_object* v___y_2958_; uint8_t v___y_2959_; uint8_t v_tag_2960_; lean_object* v___x_2961_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_apply_spec__1___redArg(v_mvarId_2932_, v___y_2956_, v___y_2935_);
v___y_2958_ = _res.v0;
v___y_2959_ = _res.v1;
}
lean_dec(v___y_2958_);
v_tag_2960_ = 0;
v___x_2961_ = lean_box(v___x_2944_);
struct lean_results_1 _res = {v___x_2961_, v_tag_2960_};
return _res;
}
else
{
uint8_t v_tag_2962_; 
lean_dec(v_mvarId_2932_);
v_tag_2962_ = 1;
struct lean_results_1 _res = {v___y_2956_, v_tag_2962_};
return _res;
}
}
}
else
{
lean_object* v_a_2963_; uint8_t v_tag_2964_; 
lean_dec_ref(v___y_2934_);
lean_dec(v_mvarId_2932_);
v_a_2963_ = lean_ctor_get(v___y_2940_, 0);
lean_inc(v_a_2963_);
lean_dec_ref_known(v___y_2940_, 1);
v_tag_2964_ = 1;
struct lean_results_1 _res = {v_a_2963_, v_tag_2964_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_subsingletonElim___lam__0___boxed(lean_object* v_mvarId_2987_, lean_object* v___x_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_){
_start:
{
lean_object* v_res_2994_; 
{
struct lean_results_1 _res = l_Lean_MVarId_subsingletonElim___lam__0(v_mvarId_2987_, v___x_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_);
v_res_2994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2994_, 0, _res.v0);
}
lean_dec(v___y_2992_);
lean_dec_ref(v___y_2991_);
lean_dec(v___y_2990_);
return v_res_2994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_subsingletonElim(lean_object* v_mvarId_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_){
_start:
{
lean_object* v___x_3004_; lean_object* v___f_3005_; lean_object* v___f_3006_; 
v___x_3004_ = ((lean_object*)(l_Lean_MVarId_subsingletonElim___closed__1));
lean_inc(v_mvarId_2998_);
v___f_3005_ = lean_alloc_closure((void*)(l_Lean_MVarId_subsingletonElim___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3005_, 0, v_mvarId_2998_);
lean_closure_set(v___f_3005_, 1, v___x_3004_);
v___f_3006_ = lean_alloc_closure((void*)(l_Lean_MVarId_proofIrrelHeq___lam__1___boxed), 6, 1);
lean_closure_set(v___f_3006_, 0, v___f_3005_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_apply_spec__6___redArg(v_mvarId_2998_, v___f_3006_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_subsingletonElim___boxed(lean_object* v_mvarId_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_){
_start:
{
lean_object* v_res_3015_; 
{
struct lean_results_1 _res = l_Lean_MVarId_subsingletonElim(v_mvarId_3009_, v_a_3010_, v_a_3011_, v_a_3012_, v_a_3013_);
v_res_3015_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3015_, 0, _res.v0);
}
lean_dec(v_a_3013_);
lean_dec_ref(v_a_3012_);
lean_dec(v_a_3011_);
lean_dec_ref(v_a_3010_);
return v_res_3015_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_PrettyPrinter(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin);
lean_object* initialize_Lean_PrettyPrinter(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Apply(builtin);
}
#ifdef __cplusplus
}
#endif
