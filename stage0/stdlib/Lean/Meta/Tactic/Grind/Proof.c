// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Proof
// Imports: public import Lean.Meta.Tactic.Grind.Types import Init.Grind.Lemmas import Init.Grind.Util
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
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_congrPlaceholderProof;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_eqCongrSymmPlaceholderProof;
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqOfEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Goal_hasSameRoot(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_useFunCC___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FunInfo_getArity(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkHCongrWithArity___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_instInhabited___redArg();
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameTypeI(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Lean.Meta.Tactic.Grind.Proof"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.findCommon"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1(lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getAppArgsN"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_spec__14(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "`grind` currently cannot build congruence proofs for over-applied terms such as"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\nand"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: thm.argKinds.size == numArgs\n    "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkHCongrProof'"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 52, .m_data = "assertion violation: isSameExpr n₁.root n₂.root\n    "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkEqProofCore"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Lean.Meta.Grind.mkEqCongrSymmProof"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 225, .m_capacity = 225, .m_length = 216, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.996.0 ).hasSameRoot a₁ b₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.996.1 ).hasSameRoot b₁ a₂\n    "};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "heq_congr'"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__5_value),LEAN_SCALAR_PTR_LITERAL(12, 59, 80, 84, 143, 62, 233, 44)}};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "eq_congr'"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(203, 224, 251, 50, 71, 48, 5, 203)}};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkEqCongrSymmProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "implies_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__0_value),LEAN_SCALAR_PTR_LITERAL(141, 71, 54, 187, 9, 73, 178, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProof"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "assertion violation: rhs.getAppNumArgs == numArgs\n      "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: rhs.getAppNumArgs == numArgs\n    "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkHCongrProof"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrProof___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Grind.mkEqCongrProof"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrProof___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrProof___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__2;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrProof___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 225, .m_capacity = 225, .m_length = 216, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.510.0 ).hasSameRoot a₁ a₂ && ( __do_lift._@.Lean.Meta.Tactic.Grind.Proof.1529172837._hygCtx._hyg.510.1 ).hasSameRoot b₁ b₂\n    "};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqCongrProof___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__4;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrProof___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "heq_congr"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__5_value),LEAN_SCALAR_PTR_LITERAL(42, 237, 37, 65, 223, 91, 106, 181)}};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_mkEqCongrProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eq_congr"};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__7_value),LEAN_SCALAR_PTR_LITERAL(239, 157, 43, 237, 198, 146, 143, 97)}};
static const lean_object* l_Lean_Meta_Grind_mkEqCongrProof___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_mkEqCongrProof___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkEqCongrProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "nestedDecidable"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__6_value),LEAN_SCALAR_PTR_LITERAL(65, 76, 105, 85, 179, 183, 200, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "nestedDecidable_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(215, 141, 232, 33, 101, 236, 126, 130)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nestedProof"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__8_value),LEAN_SCALAR_PTR_LITERAL(182, 140, 29, 19, 223, 104, 218, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "nestedProof_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(222, 120, 160, 223, 90, 155, 239, 231)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofTo"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkProofFrom"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__3_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "_private.Lean.Meta.Tactic.Grind.Proof.0.Lean.Meta.Grind.mkCongrProofFunCC.go"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqCongrProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_mkEqProofImpl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "internal `grind` error, `mkEqProof` invoked with terms of different types"};
static const lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkEqProofImpl___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqProofImpl___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__1;
static const lean_string_object l_Lean_Meta_Grind_mkEqProofImpl___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nhas type"};
static const lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_mkEqProofImpl___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqProofImpl___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__3;
static const lean_string_object l_Lean_Meta_Grind_mkEqProofImpl___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\nbut"};
static const lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_mkEqProofImpl___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkEqProofImpl___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkEqProofImpl___closed__5;
LEAN_EXPORT lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqProofImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_grind_mk_heq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkHEqProofImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof(lean_object* v_h_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_infer_type(v_h_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_);
if (lean_ptr_tag(v___x_10_) == 0)
{
lean_object* v_a_11_; lean_object* v___y_12_; uint8_t v___y_13_; 
v_a_11_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_a_11_);
lean_dec_ref_known(v___x_10_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_11_, v_a_5_, v_a_6_, v_a_7_, v_a_8_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
lean_object* v___x_14_; uint8_t v___x_15_; uint8_t v_tag_16_; lean_object* v___x_17_; 
v___x_14_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1));
v___x_15_ = l_Lean_Expr_isAppOf(v___y_12_, v___x_14_);
lean_dec(v___y_12_);
v_tag_16_ = 0;
v___x_17_ = lean_box(v___x_15_);
struct lean_results_1 _res = {v___x_17_, v_tag_16_};
return _res;
}
else
{
uint8_t v_tag_18_; 
v_tag_18_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_18_};
return _res;
}
}
else
{
lean_object* v_a_19_; uint8_t v_tag_20_; 
v_a_19_ = lean_ctor_get(v___x_10_, 0);
lean_inc(v_a_19_);
lean_dec_ref_known(v___x_10_, 1);
v_tag_20_ = 1;
struct lean_results_1 _res = {v_a_19_, v_tag_20_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___boxed(lean_object* v_h_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_){
_start:
{
lean_object* v_res_27_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof(v_h_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_);
v_res_27_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_27_, 0, _res.v0);
}
lean_dec(v_a_25_);
lean_dec_ref(v_a_24_);
lean_dec(v_a_23_);
lean_dec_ref(v_a_22_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix(lean_object* v_a_28_, lean_object* v_b_29_){
_start:
{
size_t v___x_30_; size_t v___x_31_; uint8_t v___x_32_; 
v___x_30_ = lean_ptr_addr(v_a_28_);
v___x_31_ = lean_ptr_addr(v_b_29_);
v___x_32_ = lean_usize_dec_eq(v___x_30_, v___x_31_);
if (v___x_32_ == 0)
{
uint8_t v___x_33_; 
v___x_33_ = l_Lean_Expr_isApp(v_a_28_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; 
lean_dec_ref(v_a_28_);
v___x_34_ = lean_box(0);
return v___x_34_;
}
else
{
uint8_t v___x_35_; 
v___x_35_ = l_Lean_Expr_isApp(v_b_29_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; 
lean_dec_ref(v_a_28_);
v___x_36_ = lean_box(0);
return v___x_36_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_37_ = l_Lean_Expr_appFn_x21(v_a_28_);
lean_dec_ref(v_a_28_);
v___x_38_ = l_Lean_Expr_appFn_x21(v_b_29_);
v___x_39_ = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix(v___x_37_, v___x_38_);
lean_dec_ref(v___x_38_);
if (lean_obj_tag(v___x_39_) == 1)
{
lean_object* v_val_40_; lean_object* v___x_42_; uint8_t v_isShared_43_; uint8_t v_isSharedCheck_58_; 
v_val_40_ = lean_ctor_get(v___x_39_, 0);
v_isSharedCheck_58_ = !lean_is_exclusive(v___x_39_);
if (v_isSharedCheck_58_ == 0)
{
v___x_42_ = v___x_39_;
v_isShared_43_ = v_isSharedCheck_58_;
goto v_resetjp_41_;
}
else
{
lean_inc(v_val_40_);
lean_dec(v___x_39_);
v___x_42_ = lean_box(0);
v_isShared_43_ = v_isSharedCheck_58_;
goto v_resetjp_41_;
}
v_resetjp_41_:
{
lean_object* v_fst_44_; lean_object* v_snd_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_57_; 
v_fst_44_ = lean_ctor_get(v_val_40_, 0);
v_snd_45_ = lean_ctor_get(v_val_40_, 1);
v_isSharedCheck_57_ = !lean_is_exclusive(v_val_40_);
if (v_isSharedCheck_57_ == 0)
{
v___x_47_ = v_val_40_;
v_isShared_48_ = v_isSharedCheck_57_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_snd_45_);
lean_inc(v_fst_44_);
lean_dec(v_val_40_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_57_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_52_; 
v___x_49_ = lean_unsigned_to_nat(1u);
v___x_50_ = lean_nat_add(v_snd_45_, v___x_49_);
lean_dec(v_snd_45_);
if (v_isShared_48_ == 0)
{
lean_ctor_set(v___x_47_, 1, v___x_50_);
v___x_52_ = v___x_47_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_56_; 
v_reuseFailAlloc_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_56_, 0, v_fst_44_);
lean_ctor_set(v_reuseFailAlloc_56_, 1, v___x_50_);
v___x_52_ = v_reuseFailAlloc_56_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
lean_object* v___x_54_; 
if (v_isShared_43_ == 0)
{
lean_ctor_set(v___x_42_, 0, v___x_52_);
v___x_54_ = v___x_42_;
goto v_reusejp_53_;
}
else
{
lean_object* v_reuseFailAlloc_55_; 
v_reuseFailAlloc_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_55_, 0, v___x_52_);
v___x_54_ = v_reuseFailAlloc_55_;
goto v_reusejp_53_;
}
v_reusejp_53_:
{
return v___x_54_;
}
}
}
}
}
else
{
lean_object* v___x_59_; 
lean_dec(v___x_39_);
v___x_59_ = lean_box(0);
return v___x_59_;
}
}
}
}
else
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_60_ = lean_unsigned_to_nat(0u);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v_a_28_);
lean_ctor_set(v___x_61_, 1, v___x_60_);
v___x_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
return v___x_62_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix___boxed(lean_object* v_a_63_, lean_object* v_b_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix(v_a_63_, v_b_64_);
lean_dec_ref(v_b_64_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof(lean_object* v_h_66_, uint8_t v_flipped_67_, uint8_t v_heq_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
lean_object* v_h_x27_75_; lean_object* v___y_76_; lean_object* v___y_77_; lean_object* v___y_78_; lean_object* v___y_79_; 
if (v_heq_68_ == 0)
{
v_h_x27_75_ = v_h_66_;
v___y_76_ = v_a_69_;
v___y_77_ = v_a_70_;
v___y_78_ = v_a_71_;
v___y_79_ = v_a_72_;
goto v___jp_74_;
}
else
{
lean_object* v___y_85_; uint8_t v___y_86_; 
lean_inc_ref(v_h_66_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof(v_h_66_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v___y_85_ = _res.v0;
v___y_86_ = _res.v1;
}
if (v___y_86_ == 0)
{
uint8_t v___x_87_; 
v___x_87_ = lean_unbox(v___y_85_);
lean_dec(v___y_85_);
if (v___x_87_ == 0)
{
v_h_x27_75_ = v_h_66_;
v___y_76_ = v_a_69_;
v___y_77_ = v_a_70_;
v___y_78_ = v_a_71_;
v___y_79_ = v_a_72_;
goto v___jp_74_;
}
else
{
lean_object* v___y_88_; uint8_t v___y_89_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqOfEq(v_h_66_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
v_h_x27_75_ = v___y_88_;
v___y_76_ = v_a_69_;
v___y_77_ = v_a_70_;
v___y_78_ = v_a_71_;
v___y_79_ = v_a_72_;
goto v___jp_74_;
}
else
{
struct lean_results_1 _res = {v___y_88_, v___y_89_};
return _res;
}
}
}
else
{
uint8_t v_tag_90_; 
lean_dec_ref(v_h_66_);
v_tag_90_ = 1;
struct lean_results_1 _res = {v___y_85_, v_tag_90_};
return _res;
}
}
v___jp_74_:
{
if (v_flipped_67_ == 0)
{
uint8_t v_tag_80_; 
v_tag_80_ = 0;
struct lean_results_1 _res = {v_h_x27_75_, v_tag_80_};
return _res;
}
else
{
if (v_heq_68_ == 0)
{
return l_Lean_Meta_mkEqSymm(v_h_x27_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
}
else
{
return l_Lean_Meta_mkHEqSymm(v_h_x27_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof___boxed(lean_object* v_h_91_, lean_object* v_flipped_92_, lean_object* v_heq_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_){
_start:
{
uint8_t v_flipped_boxed_99_; uint8_t v_heq_boxed_100_; lean_object* v_res_101_; 
v_flipped_boxed_99_ = lean_unbox(v_flipped_92_);
v_heq_boxed_100_ = lean_unbox(v_heq_93_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof(v_h_91_, v_flipped_boxed_99_, v_heq_boxed_100_, v_a_94_, v_a_95_, v_a_96_, v_a_97_);
v_res_101_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_101_, 0, _res.v0);
}
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
return v_res_101_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl(lean_object* v_a_102_, uint8_t v_heq_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
if (v_heq_103_ == 0)
{
return l_Lean_Meta_mkEqRefl(v_a_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
else
{
return l_Lean_Meta_mkHEqRefl(v_a_102_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl___boxed(lean_object* v_a_113_, lean_object* v_heq_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
uint8_t v_heq_boxed_120_; lean_object* v_res_121_; 
v_heq_boxed_120_ = lean_unbox(v_heq_114_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl(v_a_113_, v_heq_boxed_120_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
return v_res_121_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans(lean_object* v_h_u2081_122_, lean_object* v_h_u2082_123_, uint8_t v_heq_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
if (v_heq_124_ == 0)
{
return l_Lean_Meta_mkEqTrans(v_h_u2081_122_, v_h_u2082_123_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
}
else
{
return l_Lean_Meta_mkHEqTrans(v_h_u2081_122_, v_h_u2082_123_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans___boxed(lean_object* v_h_u2081_134_, lean_object* v_h_u2082_135_, lean_object* v_heq_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
uint8_t v_heq_boxed_142_; lean_object* v_res_143_; 
v_heq_boxed_142_ = lean_unbox(v_heq_136_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans(v_h_u2081_134_, v_h_u2082_135_, v_heq_boxed_142_, v_a_137_, v_a_138_, v_a_139_, v_a_140_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
lean_dec_ref(v_a_137_);
return v_res_143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27(lean_object* v_h_u2081_144_, lean_object* v_h_u2082_145_, uint8_t v_heq_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
if (lean_obj_tag(v_h_u2081_144_) == 1)
{
lean_object* v_val_152_; 
v_val_152_ = lean_ctor_get(v_h_u2081_144_, 0);
lean_inc(v_val_152_);
lean_dec_ref_known(v_h_u2081_144_, 1);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans(v_val_152_, v_h_u2082_145_, v_heq_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
}
else
{
uint8_t v_tag_155_; 
lean_dec(v_h_u2081_144_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v_h_u2082_145_, v_tag_155_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27___boxed(lean_object* v_h_u2081_156_, lean_object* v_h_u2082_157_, lean_object* v_heq_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
uint8_t v_heq_boxed_164_; lean_object* v_res_165_; 
v_heq_boxed_164_ = lean_unbox(v_heq_158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27(v_h_u2081_156_, v_h_u2082_157_, v_heq_boxed_164_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v_res_165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_165_, 0, _res.v0);
}
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
return v_res_165_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(lean_object* v_h_166_, uint8_t v_heq_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
if (v_heq_167_ == 0)
{
return l_Lean_Meta_mkEqOfHEq(v_h_166_, v_heq_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
}
else
{
uint8_t v_tag_175_; 
v_tag_175_ = 0;
struct lean_results_1 _res = {v_h_166_, v_tag_175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded___boxed(lean_object* v_h_176_, lean_object* v_heq_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
uint8_t v_heq_boxed_183_; lean_object* v_res_184_; 
v_heq_boxed_183_ = lean_unbox(v_heq_177_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v_h_176_, v_heq_boxed_183_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
v_res_184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_184_, 0, _res.v0);
}
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
return v_res_184_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0(void){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_185_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3(lean_object* v_msg_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_9783__overap_199_; lean_object* v___x_200_; 
v___x_198_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0);
v___x_9783__overap_199_ = lean_panic_fn_borrowed(v___x_198_, v_msg_186_);
lean_inc(v___y_196_);
lean_inc_ref(v___y_195_);
lean_inc(v___y_194_);
lean_inc_ref(v___y_193_);
lean_inc(v___y_192_);
lean_inc_ref(v___y_191_);
lean_inc(v___y_190_);
lean_inc_ref(v___y_189_);
lean_inc(v___y_188_);
lean_inc(v___y_187_);
v___x_200_ = lean_apply_11(v___x_9783__overap_199_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_200_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_200_);
lean_dec_ref(v___x_200_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___boxed(lean_object* v_msg_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3(v_msg_201_, v___y_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
lean_dec(v___y_203_);
lean_dec(v___y_202_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(lean_object* v_msg_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_10345__overap_227_; lean_object* v___x_228_; 
v___x_226_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0);
v___x_10345__overap_227_ = lean_panic_fn_borrowed(v___x_226_, v_msg_214_);
lean_inc(v___y_224_);
lean_inc_ref(v___y_223_);
lean_inc(v___y_222_);
lean_inc_ref(v___y_221_);
lean_inc(v___y_220_);
lean_inc_ref(v___y_219_);
lean_inc(v___y_218_);
lean_inc_ref(v___y_217_);
lean_inc(v___y_216_);
lean_inc(v___y_215_);
v___x_228_ = lean_apply_11(v___x_10345__overap_227_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_228_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_228_);
lean_dec_ref(v___x_228_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5___boxed(lean_object* v_msg_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_){
_start:
{
lean_object* v_res_241_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v_msg_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
v_res_241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_241_, 0, _res.v0);
}
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec(v___y_230_);
return v_res_241_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg(lean_object* v_t_242_, lean_object* v_k_243_){
_start:
{
if (!lean_is_scalar(v_t_242_))
{
lean_object* v_k_244_; lean_object* v_v_245_; lean_object* v_l_246_; lean_object* v_r_247_; uint8_t v___x_248_; 
v_k_244_ = lean_ctor_get(v_t_242_, 1);
v_v_245_ = lean_ctor_get(v_t_242_, 2);
v_l_246_ = lean_ctor_get(v_t_242_, 3);
v_r_247_ = lean_ctor_get(v_t_242_, 4);
v___x_248_ = lean_nat_dec_lt(v_k_243_, v_k_244_);
if (v___x_248_ == 0)
{
uint8_t v___x_249_; 
v___x_249_ = lean_nat_dec_eq(v_k_243_, v_k_244_);
if (v___x_249_ == 0)
{
v_t_242_ = v_r_247_;
goto _start;
}
else
{
lean_object* v___x_251_; 
lean_inc(v_v_245_);
v___x_251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_251_, 0, v_v_245_);
return v___x_251_;
}
}
else
{
v_t_242_ = v_l_246_;
goto _start;
}
}
else
{
lean_object* v___x_253_; 
v___x_253_ = lean_box(0);
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg___boxed(lean_object* v_t_254_, lean_object* v_k_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg(v_t_254_, v_k_255_);
lean_dec(v_k_255_);
lean_dec(v_t_254_);
return v_res_256_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_260_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_261_ = lean_unsigned_to_nat(35u);
v___x_262_ = lean_unsigned_to_nat(87u);
v___x_263_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__1));
v___x_264_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_265_ = l_mkPanicMessageWithDecl(v___x_264_, v___x_263_, v___x_262_, v___x_261_, v___x_260_);
return v___x_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg(lean_object* v___x_266_, lean_object* v_a_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_){
_start:
{
lean_object* v_snd_279_; lean_object* v___x_281_; uint8_t v_isShared_282_; uint8_t v_isSharedCheck_310_; 
v_snd_279_ = lean_ctor_get(v_a_267_, 1);
v_isSharedCheck_310_ = !lean_is_exclusive(v_a_267_);
if (v_isSharedCheck_310_ == 0)
{
lean_object* v_unused_311_; 
v_unused_311_ = lean_ctor_get(v_a_267_, 0);
lean_dec(v_unused_311_);
v___x_281_ = v_a_267_;
v_isShared_282_ = v_isSharedCheck_310_;
goto v_resetjp_280_;
}
else
{
lean_inc(v_snd_279_);
lean_dec(v_a_267_);
v___x_281_ = lean_box(0);
v_isShared_282_ = v_isSharedCheck_310_;
goto v_resetjp_280_;
}
v_resetjp_280_:
{
lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___y_285_; uint8_t v___y_286_; 
v___x_283_ = lean_box(0);
v___x_284_ = lean_st_ref_get(v___y_268_);
lean_inc(v_snd_279_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_284_, v_snd_279_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v___y_285_ = _res.v0;
v___y_286_ = _res.v1;
}
lean_dec(v___x_284_);
if (v___y_286_ == 0)
{
lean_object* v_target_x3f_287_; lean_object* v_idx_288_; lean_object* v___x_289_; 
v_target_x3f_287_ = lean_ctor_get(v___y_285_, 4);
lean_inc(v_target_x3f_287_);
v_idx_288_ = lean_ctor_get(v___y_285_, 7);
lean_inc(v_idx_288_);
lean_dec(v___y_285_);
v___x_289_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg(v___x_266_, v_idx_288_);
lean_dec(v_idx_288_);
if (lean_obj_tag(v___x_289_) == 1)
{
lean_object* v___x_291_; 
lean_dec(v_target_x3f_287_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 0, v___x_289_);
v___x_291_ = v___x_281_;
goto v_reusejp_290_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v___x_289_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_snd_279_);
v___x_291_ = v_reuseFailAlloc_293_;
goto v_reusejp_290_;
}
v_reusejp_290_:
{
uint8_t v_tag_292_; 
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_292_};
return _res;
}
}
else
{
lean_dec(v___x_289_);
if (lean_obj_tag(v_target_x3f_287_) == 1)
{
lean_object* v_val_294_; lean_object* v___x_296_; 
lean_dec(v_snd_279_);
v_val_294_ = lean_ctor_get(v_target_x3f_287_, 0);
lean_inc(v_val_294_);
lean_dec_ref_known(v_target_x3f_287_, 1);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 1, v_val_294_);
lean_ctor_set(v___x_281_, 0, v___x_283_);
v___x_296_ = v___x_281_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v___x_283_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_val_294_);
v___x_296_ = v_reuseFailAlloc_299_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
v_a_267_ = v___x_296_;
goto _start;
}
}
else
{
lean_object* v___x_300_; lean_object* v___y_301_; uint8_t v___y_302_; 
lean_dec(v_target_x3f_287_);
v___x_300_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__3);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3(v___x_300_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
if (v___y_302_ == 0)
{
lean_object* v___x_304_; 
lean_dec(v___y_301_);
if (v_isShared_282_ == 0)
{
lean_ctor_set(v___x_281_, 0, v___x_283_);
v___x_304_ = v___x_281_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_307_; 
v_reuseFailAlloc_307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_307_, 0, v___x_283_);
lean_ctor_set(v_reuseFailAlloc_307_, 1, v_snd_279_);
v___x_304_ = v_reuseFailAlloc_307_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
v_a_267_ = v___x_304_;
goto _start;
}
}
else
{
uint8_t v_tag_308_; 
lean_del_object(v___x_281_);
lean_dec(v_snd_279_);
v_tag_308_ = 1;
struct lean_results_1 _res = {v___y_301_, v_tag_308_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_309_; 
lean_del_object(v___x_281_);
lean_dec(v_snd_279_);
v_tag_309_ = 1;
struct lean_results_1 _res = {v___y_285_, v_tag_309_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___boxed(lean_object* v___x_312_, lean_object* v_a_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg(v___x_312_, v_a_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec(v___y_315_);
lean_dec(v___y_314_);
lean_dec(v___x_312_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(lean_object* v_k_326_, lean_object* v_v_327_, lean_object* v_t_328_){
_start:
{
if (!lean_is_scalar(v_t_328_))
{
lean_object* v_size_329_; lean_object* v_k_330_; lean_object* v_v_331_; lean_object* v_l_332_; lean_object* v_r_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_596_; 
v_size_329_ = lean_ctor_get(v_t_328_, 0);
v_k_330_ = lean_ctor_get(v_t_328_, 1);
v_v_331_ = lean_ctor_get(v_t_328_, 2);
v_l_332_ = lean_ctor_get(v_t_328_, 3);
v_r_333_ = lean_ctor_get(v_t_328_, 4);
v_isSharedCheck_596_ = !lean_is_exclusive(v_t_328_);
if (v_isSharedCheck_596_ == 0)
{
v___x_335_ = v_t_328_;
v_isShared_336_ = v_isSharedCheck_596_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_r_333_);
lean_inc(v_l_332_);
lean_inc(v_v_331_);
lean_inc(v_k_330_);
lean_inc(v_size_329_);
lean_dec(v_t_328_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_596_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
uint8_t v___x_337_; 
v___x_337_ = lean_nat_dec_lt(v_k_326_, v_k_330_);
if (v___x_337_ == 0)
{
uint8_t v___x_338_; 
v___x_338_ = lean_nat_dec_eq(v_k_326_, v_k_330_);
if (v___x_338_ == 0)
{
lean_object* v_impl_339_; lean_object* v___x_340_; 
lean_dec(v_size_329_);
v_impl_339_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(v_k_326_, v_v_327_, v_r_333_);
v___x_340_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_332_))
{
lean_object* v_size_341_; lean_object* v_size_342_; lean_object* v_k_343_; lean_object* v_v_344_; lean_object* v_l_345_; lean_object* v_r_346_; lean_object* v___x_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v_size_341_ = lean_ctor_get(v_l_332_, 0);
v_size_342_ = lean_ctor_get(v_impl_339_, 0);
v_k_343_ = lean_ctor_get(v_impl_339_, 1);
v_v_344_ = lean_ctor_get(v_impl_339_, 2);
v_l_345_ = lean_ctor_get(v_impl_339_, 3);
lean_inc(v_l_345_);
v_r_346_ = lean_ctor_get(v_impl_339_, 4);
v___x_347_ = lean_unsigned_to_nat(3u);
v___x_348_ = lean_nat_mul(v___x_347_, v_size_341_);
v___x_349_ = lean_nat_dec_lt(v___x_348_, v_size_342_);
lean_dec(v___x_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
lean_dec(v_l_345_);
v___x_350_ = lean_nat_add(v___x_340_, v_size_341_);
v___x_351_ = lean_nat_add(v___x_350_, v_size_342_);
lean_dec(v___x_350_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_impl_339_);
lean_ctor_set(v___x_335_, 0, v___x_351_);
v___x_353_ = v___x_335_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_351_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_354_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_354_, 3, v_l_332_);
lean_ctor_set(v_reuseFailAlloc_354_, 4, v_impl_339_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
else
{
lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_409_; 
lean_inc(v_r_346_);
lean_inc(v_v_344_);
lean_inc(v_k_343_);
lean_inc(v_size_342_);
v_isSharedCheck_409_ = !lean_is_exclusive(v_impl_339_);
if (v_isSharedCheck_409_ == 0)
{
lean_object* v_unused_410_; lean_object* v_unused_411_; lean_object* v_unused_412_; lean_object* v_unused_413_; lean_object* v_unused_414_; 
v_unused_410_ = lean_ctor_get(v_impl_339_, 4);
lean_dec(v_unused_410_);
v_unused_411_ = lean_ctor_get(v_impl_339_, 3);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_impl_339_, 2);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_impl_339_, 1);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_impl_339_, 0);
lean_dec(v_unused_414_);
v___x_356_ = v_impl_339_;
v_isShared_357_ = v_isSharedCheck_409_;
goto v_resetjp_355_;
}
else
{
lean_dec(v_impl_339_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_409_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v_size_358_; lean_object* v_k_359_; lean_object* v_v_360_; lean_object* v_l_361_; lean_object* v_r_362_; lean_object* v_size_363_; lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v_size_358_ = lean_ctor_get(v_l_345_, 0);
v_k_359_ = lean_ctor_get(v_l_345_, 1);
v_v_360_ = lean_ctor_get(v_l_345_, 2);
v_l_361_ = lean_ctor_get(v_l_345_, 3);
v_r_362_ = lean_ctor_get(v_l_345_, 4);
v_size_363_ = lean_ctor_get(v_r_346_, 0);
v___x_364_ = lean_unsigned_to_nat(2u);
v___x_365_ = lean_nat_mul(v___x_364_, v_size_363_);
v___x_366_ = lean_nat_dec_lt(v_size_358_, v___x_365_);
lean_dec(v___x_365_);
if (v___x_366_ == 0)
{
lean_object* v___x_368_; uint8_t v_isShared_369_; uint8_t v_isSharedCheck_394_; 
lean_inc(v_r_362_);
lean_inc(v_l_361_);
lean_inc(v_v_360_);
lean_inc(v_k_359_);
v_isSharedCheck_394_ = !lean_is_exclusive(v_l_345_);
if (v_isSharedCheck_394_ == 0)
{
lean_object* v_unused_395_; lean_object* v_unused_396_; lean_object* v_unused_397_; lean_object* v_unused_398_; lean_object* v_unused_399_; 
v_unused_395_ = lean_ctor_get(v_l_345_, 4);
lean_dec(v_unused_395_);
v_unused_396_ = lean_ctor_get(v_l_345_, 3);
lean_dec(v_unused_396_);
v_unused_397_ = lean_ctor_get(v_l_345_, 2);
lean_dec(v_unused_397_);
v_unused_398_ = lean_ctor_get(v_l_345_, 1);
lean_dec(v_unused_398_);
v_unused_399_ = lean_ctor_get(v_l_345_, 0);
lean_dec(v_unused_399_);
v___x_368_ = v_l_345_;
v_isShared_369_ = v_isSharedCheck_394_;
goto v_resetjp_367_;
}
else
{
lean_dec(v_l_345_);
v___x_368_ = lean_box(0);
v_isShared_369_ = v_isSharedCheck_394_;
goto v_resetjp_367_;
}
v_resetjp_367_:
{
lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___y_373_; lean_object* v___y_374_; lean_object* v___y_375_; lean_object* v___y_384_; 
v___x_370_ = lean_nat_add(v___x_340_, v_size_341_);
v___x_371_ = lean_nat_add(v___x_370_, v_size_342_);
lean_dec(v_size_342_);
if (!lean_is_scalar(v_l_361_))
{
lean_object* v_size_392_; 
v_size_392_ = lean_ctor_get(v_l_361_, 0);
lean_inc(v_size_392_);
v___y_384_ = v_size_392_;
goto v___jp_383_;
}
else
{
lean_object* v___x_393_; 
v___x_393_ = lean_unsigned_to_nat(0u);
v___y_384_ = v___x_393_;
goto v___jp_383_;
}
v___jp_372_:
{
lean_object* v___x_376_; lean_object* v___x_378_; 
v___x_376_ = lean_nat_add(v___y_374_, v___y_375_);
lean_dec(v___y_375_);
lean_dec(v___y_374_);
if (v_isShared_369_ == 0)
{
lean_ctor_set(v___x_368_, 4, v_r_346_);
lean_ctor_set(v___x_368_, 3, v_r_362_);
lean_ctor_set(v___x_368_, 2, v_v_344_);
lean_ctor_set(v___x_368_, 1, v_k_343_);
lean_ctor_set(v___x_368_, 0, v___x_376_);
v___x_378_ = v___x_368_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_382_; 
v_reuseFailAlloc_382_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_382_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_382_, 1, v_k_343_);
lean_ctor_set(v_reuseFailAlloc_382_, 2, v_v_344_);
lean_ctor_set(v_reuseFailAlloc_382_, 3, v_r_362_);
lean_ctor_set(v_reuseFailAlloc_382_, 4, v_r_346_);
v___x_378_ = v_reuseFailAlloc_382_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
lean_object* v___x_380_; 
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 4, v___x_378_);
lean_ctor_set(v___x_356_, 3, v___y_373_);
lean_ctor_set(v___x_356_, 2, v_v_360_);
lean_ctor_set(v___x_356_, 1, v_k_359_);
lean_ctor_set(v___x_356_, 0, v___x_371_);
v___x_380_ = v___x_356_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_371_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v_k_359_);
lean_ctor_set(v_reuseFailAlloc_381_, 2, v_v_360_);
lean_ctor_set(v_reuseFailAlloc_381_, 3, v___y_373_);
lean_ctor_set(v_reuseFailAlloc_381_, 4, v___x_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
v___jp_383_:
{
lean_object* v___x_385_; lean_object* v___x_387_; 
v___x_385_ = lean_nat_add(v___x_370_, v___y_384_);
lean_dec(v___y_384_);
lean_dec(v___x_370_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_l_361_);
lean_ctor_set(v___x_335_, 0, v___x_385_);
v___x_387_ = v___x_335_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v___x_385_);
lean_ctor_set(v_reuseFailAlloc_391_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_391_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_391_, 3, v_l_332_);
lean_ctor_set(v_reuseFailAlloc_391_, 4, v_l_361_);
v___x_387_ = v_reuseFailAlloc_391_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
lean_object* v___x_388_; 
v___x_388_ = lean_nat_add(v___x_340_, v_size_363_);
if (!lean_is_scalar(v_r_362_))
{
lean_object* v_size_389_; 
v_size_389_ = lean_ctor_get(v_r_362_, 0);
lean_inc(v_size_389_);
v___y_373_ = v___x_387_;
v___y_374_ = v___x_388_;
v___y_375_ = v_size_389_;
goto v___jp_372_;
}
else
{
lean_object* v___x_390_; 
v___x_390_ = lean_unsigned_to_nat(0u);
v___y_373_ = v___x_387_;
v___y_374_ = v___x_388_;
v___y_375_ = v___x_390_;
goto v___jp_372_;
}
}
}
}
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_400_ = lean_nat_add(v___x_340_, v_size_341_);
v___x_401_ = lean_nat_add(v___x_400_, v_size_342_);
lean_dec(v_size_342_);
v___x_402_ = lean_nat_add(v___x_400_, v_size_358_);
lean_dec(v___x_400_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 4, v_l_345_);
lean_ctor_set(v___x_356_, 3, v_l_332_);
lean_ctor_set(v___x_356_, 2, v_v_331_);
lean_ctor_set(v___x_356_, 1, v_k_330_);
lean_ctor_set(v___x_356_, 0, v___x_402_);
v___x_404_ = v___x_356_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_408_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_408_, 3, v_l_332_);
lean_ctor_set(v_reuseFailAlloc_408_, 4, v_l_345_);
v___x_404_ = v_reuseFailAlloc_408_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_406_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_r_346_);
lean_ctor_set(v___x_335_, 3, v___x_404_);
lean_ctor_set(v___x_335_, 2, v_v_344_);
lean_ctor_set(v___x_335_, 1, v_k_343_);
lean_ctor_set(v___x_335_, 0, v___x_401_);
v___x_406_ = v___x_335_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v___x_401_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_k_343_);
lean_ctor_set(v_reuseFailAlloc_407_, 2, v_v_344_);
lean_ctor_set(v_reuseFailAlloc_407_, 3, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_407_, 4, v_r_346_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
}
}
}
else
{
lean_object* v_l_415_; 
v_l_415_ = lean_ctor_get(v_impl_339_, 3);
lean_inc(v_l_415_);
if (!lean_is_scalar(v_l_415_))
{
lean_object* v_r_416_; lean_object* v_k_417_; lean_object* v_v_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_441_; 
v_r_416_ = lean_ctor_get(v_impl_339_, 4);
v_k_417_ = lean_ctor_get(v_impl_339_, 1);
v_v_418_ = lean_ctor_get(v_impl_339_, 2);
v_isSharedCheck_441_ = !lean_is_exclusive(v_impl_339_);
if (v_isSharedCheck_441_ == 0)
{
lean_object* v_unused_442_; lean_object* v_unused_443_; 
v_unused_442_ = lean_ctor_get(v_impl_339_, 3);
lean_dec(v_unused_442_);
v_unused_443_ = lean_ctor_get(v_impl_339_, 0);
lean_dec(v_unused_443_);
v___x_420_ = v_impl_339_;
v_isShared_421_ = v_isSharedCheck_441_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_r_416_);
lean_inc(v_v_418_);
lean_inc(v_k_417_);
lean_dec(v_impl_339_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_441_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v_k_422_; lean_object* v_v_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_437_; 
v_k_422_ = lean_ctor_get(v_l_415_, 1);
v_v_423_ = lean_ctor_get(v_l_415_, 2);
v_isSharedCheck_437_ = !lean_is_exclusive(v_l_415_);
if (v_isSharedCheck_437_ == 0)
{
lean_object* v_unused_438_; lean_object* v_unused_439_; lean_object* v_unused_440_; 
v_unused_438_ = lean_ctor_get(v_l_415_, 4);
lean_dec(v_unused_438_);
v_unused_439_ = lean_ctor_get(v_l_415_, 3);
lean_dec(v_unused_439_);
v_unused_440_ = lean_ctor_get(v_l_415_, 0);
lean_dec(v_unused_440_);
v___x_425_ = v_l_415_;
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_v_423_);
lean_inc(v_k_422_);
lean_dec(v_l_415_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_427_; lean_object* v___x_429_; 
v___x_427_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_416_, 2);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 4, v_r_416_);
lean_ctor_set(v___x_425_, 3, v_r_416_);
lean_ctor_set(v___x_425_, 2, v_v_331_);
lean_ctor_set(v___x_425_, 1, v_k_330_);
lean_ctor_set(v___x_425_, 0, v___x_340_);
v___x_429_ = v___x_425_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_436_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_436_, 3, v_r_416_);
lean_ctor_set(v_reuseFailAlloc_436_, 4, v_r_416_);
v___x_429_ = v_reuseFailAlloc_436_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_431_; 
lean_inc(v_r_416_);
if (v_isShared_421_ == 0)
{
lean_ctor_set(v___x_420_, 3, v_r_416_);
lean_ctor_set(v___x_420_, 0, v___x_340_);
v___x_431_ = v___x_420_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_k_417_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_v_418_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v_r_416_);
lean_ctor_set(v_reuseFailAlloc_435_, 4, v_r_416_);
v___x_431_ = v_reuseFailAlloc_435_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_433_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v___x_431_);
lean_ctor_set(v___x_335_, 3, v___x_429_);
lean_ctor_set(v___x_335_, 2, v_v_423_);
lean_ctor_set(v___x_335_, 1, v_k_422_);
lean_ctor_set(v___x_335_, 0, v___x_427_);
v___x_433_ = v___x_335_;
goto v_reusejp_432_;
}
else
{
lean_object* v_reuseFailAlloc_434_; 
v_reuseFailAlloc_434_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_434_, 0, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_434_, 1, v_k_422_);
lean_ctor_set(v_reuseFailAlloc_434_, 2, v_v_423_);
lean_ctor_set(v_reuseFailAlloc_434_, 3, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_434_, 4, v___x_431_);
v___x_433_ = v_reuseFailAlloc_434_;
goto v_reusejp_432_;
}
v_reusejp_432_:
{
return v___x_433_;
}
}
}
}
}
}
else
{
lean_object* v_r_444_; 
v_r_444_ = lean_ctor_get(v_impl_339_, 4);
lean_inc(v_r_444_);
if (!lean_is_scalar(v_r_444_))
{
lean_object* v_k_445_; lean_object* v_v_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_457_; 
v_k_445_ = lean_ctor_get(v_impl_339_, 1);
v_v_446_ = lean_ctor_get(v_impl_339_, 2);
v_isSharedCheck_457_ = !lean_is_exclusive(v_impl_339_);
if (v_isSharedCheck_457_ == 0)
{
lean_object* v_unused_458_; lean_object* v_unused_459_; lean_object* v_unused_460_; 
v_unused_458_ = lean_ctor_get(v_impl_339_, 4);
lean_dec(v_unused_458_);
v_unused_459_ = lean_ctor_get(v_impl_339_, 3);
lean_dec(v_unused_459_);
v_unused_460_ = lean_ctor_get(v_impl_339_, 0);
lean_dec(v_unused_460_);
v___x_448_ = v_impl_339_;
v_isShared_449_ = v_isSharedCheck_457_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_v_446_);
lean_inc(v_k_445_);
lean_dec(v_impl_339_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_457_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v___x_452_; 
v___x_450_ = lean_unsigned_to_nat(3u);
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 4, v_l_415_);
lean_ctor_set(v___x_448_, 2, v_v_331_);
lean_ctor_set(v___x_448_, 1, v_k_330_);
lean_ctor_set(v___x_448_, 0, v___x_340_);
v___x_452_ = v___x_448_;
goto v_reusejp_451_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___x_340_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_456_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_456_, 3, v_l_415_);
lean_ctor_set(v_reuseFailAlloc_456_, 4, v_l_415_);
v___x_452_ = v_reuseFailAlloc_456_;
goto v_reusejp_451_;
}
v_reusejp_451_:
{
lean_object* v___x_454_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_r_444_);
lean_ctor_set(v___x_335_, 3, v___x_452_);
lean_ctor_set(v___x_335_, 2, v_v_446_);
lean_ctor_set(v___x_335_, 1, v_k_445_);
lean_ctor_set(v___x_335_, 0, v___x_450_);
v___x_454_ = v___x_335_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_450_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v_k_445_);
lean_ctor_set(v_reuseFailAlloc_455_, 2, v_v_446_);
lean_ctor_set(v_reuseFailAlloc_455_, 3, v___x_452_);
lean_ctor_set(v_reuseFailAlloc_455_, 4, v_r_444_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
return v___x_454_;
}
}
}
}
else
{
lean_object* v___x_461_; lean_object* v___x_463_; 
v___x_461_ = lean_unsigned_to_nat(2u);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_impl_339_);
lean_ctor_set(v___x_335_, 3, v_r_444_);
lean_ctor_set(v___x_335_, 0, v___x_461_);
v___x_463_ = v___x_335_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_461_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_464_, 3, v_r_444_);
lean_ctor_set(v_reuseFailAlloc_464_, 4, v_impl_339_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
}
else
{
lean_object* v___x_466_; 
lean_dec(v_v_331_);
lean_dec(v_k_330_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 2, v_v_327_);
lean_ctor_set(v___x_335_, 1, v_k_326_);
v___x_466_ = v___x_335_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_size_329_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v_k_326_);
lean_ctor_set(v_reuseFailAlloc_467_, 2, v_v_327_);
lean_ctor_set(v_reuseFailAlloc_467_, 3, v_l_332_);
lean_ctor_set(v_reuseFailAlloc_467_, 4, v_r_333_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
return v___x_466_;
}
}
}
else
{
lean_object* v_impl_468_; lean_object* v___x_469_; 
lean_dec(v_size_329_);
v_impl_468_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(v_k_326_, v_v_327_, v_l_332_);
v___x_469_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_333_))
{
lean_object* v_size_470_; lean_object* v_size_471_; lean_object* v_k_472_; lean_object* v_v_473_; lean_object* v_l_474_; lean_object* v_r_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_size_470_ = lean_ctor_get(v_r_333_, 0);
v_size_471_ = lean_ctor_get(v_impl_468_, 0);
v_k_472_ = lean_ctor_get(v_impl_468_, 1);
v_v_473_ = lean_ctor_get(v_impl_468_, 2);
v_l_474_ = lean_ctor_get(v_impl_468_, 3);
v_r_475_ = lean_ctor_get(v_impl_468_, 4);
lean_inc(v_r_475_);
v___x_476_ = lean_unsigned_to_nat(3u);
v___x_477_ = lean_nat_mul(v___x_476_, v_size_470_);
v___x_478_ = lean_nat_dec_lt(v___x_477_, v_size_471_);
lean_dec(v___x_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
lean_dec(v_r_475_);
v___x_479_ = lean_nat_add(v___x_469_, v_size_471_);
v___x_480_ = lean_nat_add(v___x_479_, v_size_470_);
lean_dec(v___x_479_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 3, v_impl_468_);
lean_ctor_set(v___x_335_, 0, v___x_480_);
v___x_482_ = v___x_335_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_483_; 
v_reuseFailAlloc_483_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_483_, 0, v___x_480_);
lean_ctor_set(v_reuseFailAlloc_483_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_483_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_483_, 3, v_impl_468_);
lean_ctor_set(v_reuseFailAlloc_483_, 4, v_r_333_);
v___x_482_ = v_reuseFailAlloc_483_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
return v___x_482_;
}
}
else
{
lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_540_; 
lean_inc(v_l_474_);
lean_inc(v_v_473_);
lean_inc(v_k_472_);
lean_inc(v_size_471_);
v_isSharedCheck_540_ = !lean_is_exclusive(v_impl_468_);
if (v_isSharedCheck_540_ == 0)
{
lean_object* v_unused_541_; lean_object* v_unused_542_; lean_object* v_unused_543_; lean_object* v_unused_544_; lean_object* v_unused_545_; 
v_unused_541_ = lean_ctor_get(v_impl_468_, 4);
lean_dec(v_unused_541_);
v_unused_542_ = lean_ctor_get(v_impl_468_, 3);
lean_dec(v_unused_542_);
v_unused_543_ = lean_ctor_get(v_impl_468_, 2);
lean_dec(v_unused_543_);
v_unused_544_ = lean_ctor_get(v_impl_468_, 1);
lean_dec(v_unused_544_);
v_unused_545_ = lean_ctor_get(v_impl_468_, 0);
lean_dec(v_unused_545_);
v___x_485_ = v_impl_468_;
v_isShared_486_ = v_isSharedCheck_540_;
goto v_resetjp_484_;
}
else
{
lean_dec(v_impl_468_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_540_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v_size_487_; lean_object* v_size_488_; lean_object* v_k_489_; lean_object* v_v_490_; lean_object* v_l_491_; lean_object* v_r_492_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v_size_487_ = lean_ctor_get(v_l_474_, 0);
v_size_488_ = lean_ctor_get(v_r_475_, 0);
v_k_489_ = lean_ctor_get(v_r_475_, 1);
v_v_490_ = lean_ctor_get(v_r_475_, 2);
v_l_491_ = lean_ctor_get(v_r_475_, 3);
v_r_492_ = lean_ctor_get(v_r_475_, 4);
v___x_493_ = lean_unsigned_to_nat(2u);
v___x_494_ = lean_nat_mul(v___x_493_, v_size_487_);
v___x_495_ = lean_nat_dec_lt(v_size_488_, v___x_494_);
lean_dec(v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_524_; 
lean_inc(v_r_492_);
lean_inc(v_l_491_);
lean_inc(v_v_490_);
lean_inc(v_k_489_);
v_isSharedCheck_524_ = !lean_is_exclusive(v_r_475_);
if (v_isSharedCheck_524_ == 0)
{
lean_object* v_unused_525_; lean_object* v_unused_526_; lean_object* v_unused_527_; lean_object* v_unused_528_; lean_object* v_unused_529_; 
v_unused_525_ = lean_ctor_get(v_r_475_, 4);
lean_dec(v_unused_525_);
v_unused_526_ = lean_ctor_get(v_r_475_, 3);
lean_dec(v_unused_526_);
v_unused_527_ = lean_ctor_get(v_r_475_, 2);
lean_dec(v_unused_527_);
v_unused_528_ = lean_ctor_get(v_r_475_, 1);
lean_dec(v_unused_528_);
v_unused_529_ = lean_ctor_get(v_r_475_, 0);
lean_dec(v_unused_529_);
v___x_497_ = v_r_475_;
v_isShared_498_ = v_isSharedCheck_524_;
goto v_resetjp_496_;
}
else
{
lean_dec(v_r_475_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_524_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___x_512_; lean_object* v___y_514_; 
v___x_499_ = lean_nat_add(v___x_469_, v_size_471_);
lean_dec(v_size_471_);
v___x_500_ = lean_nat_add(v___x_499_, v_size_470_);
lean_dec(v___x_499_);
v___x_512_ = lean_nat_add(v___x_469_, v_size_487_);
if (!lean_is_scalar(v_l_491_))
{
lean_object* v_size_522_; 
v_size_522_ = lean_ctor_get(v_l_491_, 0);
lean_inc(v_size_522_);
v___y_514_ = v_size_522_;
goto v___jp_513_;
}
else
{
lean_object* v___x_523_; 
v___x_523_ = lean_unsigned_to_nat(0u);
v___y_514_ = v___x_523_;
goto v___jp_513_;
}
v___jp_501_:
{
lean_object* v___x_505_; lean_object* v___x_507_; 
v___x_505_ = lean_nat_add(v___y_502_, v___y_504_);
lean_dec(v___y_504_);
lean_dec(v___y_502_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 4, v_r_333_);
lean_ctor_set(v___x_497_, 3, v_r_492_);
lean_ctor_set(v___x_497_, 2, v_v_331_);
lean_ctor_set(v___x_497_, 1, v_k_330_);
lean_ctor_set(v___x_497_, 0, v___x_505_);
v___x_507_ = v___x_497_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v___x_505_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v_r_492_);
lean_ctor_set(v_reuseFailAlloc_511_, 4, v_r_333_);
v___x_507_ = v_reuseFailAlloc_511_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
lean_object* v___x_509_; 
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 4, v___x_507_);
lean_ctor_set(v___x_485_, 3, v___y_503_);
lean_ctor_set(v___x_485_, 2, v_v_490_);
lean_ctor_set(v___x_485_, 1, v_k_489_);
lean_ctor_set(v___x_485_, 0, v___x_500_);
v___x_509_ = v___x_485_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v___x_500_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_k_489_);
lean_ctor_set(v_reuseFailAlloc_510_, 2, v_v_490_);
lean_ctor_set(v_reuseFailAlloc_510_, 3, v___y_503_);
lean_ctor_set(v_reuseFailAlloc_510_, 4, v___x_507_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
v___jp_513_:
{
lean_object* v___x_515_; lean_object* v___x_517_; 
v___x_515_ = lean_nat_add(v___x_512_, v___y_514_);
lean_dec(v___y_514_);
lean_dec(v___x_512_);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_l_491_);
lean_ctor_set(v___x_335_, 3, v_l_474_);
lean_ctor_set(v___x_335_, 2, v_v_473_);
lean_ctor_set(v___x_335_, 1, v_k_472_);
lean_ctor_set(v___x_335_, 0, v___x_515_);
v___x_517_ = v___x_335_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_521_; 
v_reuseFailAlloc_521_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_521_, 0, v___x_515_);
lean_ctor_set(v_reuseFailAlloc_521_, 1, v_k_472_);
lean_ctor_set(v_reuseFailAlloc_521_, 2, v_v_473_);
lean_ctor_set(v_reuseFailAlloc_521_, 3, v_l_474_);
lean_ctor_set(v_reuseFailAlloc_521_, 4, v_l_491_);
v___x_517_ = v_reuseFailAlloc_521_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; 
v___x_518_ = lean_nat_add(v___x_469_, v_size_470_);
if (!lean_is_scalar(v_r_492_))
{
lean_object* v_size_519_; 
v_size_519_ = lean_ctor_get(v_r_492_, 0);
lean_inc(v_size_519_);
v___y_502_ = v___x_518_;
v___y_503_ = v___x_517_;
v___y_504_ = v_size_519_;
goto v___jp_501_;
}
else
{
lean_object* v___x_520_; 
v___x_520_ = lean_unsigned_to_nat(0u);
v___y_502_ = v___x_518_;
v___y_503_ = v___x_517_;
v___y_504_ = v___x_520_;
goto v___jp_501_;
}
}
}
}
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_530_ = lean_nat_add(v___x_469_, v_size_471_);
lean_dec(v_size_471_);
v___x_531_ = lean_nat_add(v___x_530_, v_size_470_);
lean_dec(v___x_530_);
v___x_532_ = lean_nat_add(v___x_469_, v_size_470_);
v___x_533_ = lean_nat_add(v___x_532_, v_size_488_);
lean_dec(v___x_532_);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 4, v_r_333_);
lean_ctor_set(v___x_485_, 3, v_r_475_);
lean_ctor_set(v___x_485_, 2, v_v_331_);
lean_ctor_set(v___x_485_, 1, v_k_330_);
lean_ctor_set(v___x_485_, 0, v___x_533_);
v___x_535_ = v___x_485_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_533_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_539_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_539_, 3, v_r_475_);
lean_ctor_set(v_reuseFailAlloc_539_, 4, v_r_333_);
v___x_535_ = v_reuseFailAlloc_539_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
lean_object* v___x_537_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v___x_535_);
lean_ctor_set(v___x_335_, 3, v_l_474_);
lean_ctor_set(v___x_335_, 2, v_v_473_);
lean_ctor_set(v___x_335_, 1, v_k_472_);
lean_ctor_set(v___x_335_, 0, v___x_531_);
v___x_537_ = v___x_335_;
goto v_reusejp_536_;
}
else
{
lean_object* v_reuseFailAlloc_538_; 
v_reuseFailAlloc_538_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_538_, 0, v___x_531_);
lean_ctor_set(v_reuseFailAlloc_538_, 1, v_k_472_);
lean_ctor_set(v_reuseFailAlloc_538_, 2, v_v_473_);
lean_ctor_set(v_reuseFailAlloc_538_, 3, v_l_474_);
lean_ctor_set(v_reuseFailAlloc_538_, 4, v___x_535_);
v___x_537_ = v_reuseFailAlloc_538_;
goto v_reusejp_536_;
}
v_reusejp_536_:
{
return v___x_537_;
}
}
}
}
}
}
else
{
lean_object* v_l_546_; 
v_l_546_ = lean_ctor_get(v_impl_468_, 3);
if (!lean_is_scalar(v_l_546_))
{
lean_object* v_r_547_; lean_object* v_k_548_; lean_object* v_v_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_560_; 
lean_inc_ref(v_l_546_);
v_r_547_ = lean_ctor_get(v_impl_468_, 4);
v_k_548_ = lean_ctor_get(v_impl_468_, 1);
v_v_549_ = lean_ctor_get(v_impl_468_, 2);
v_isSharedCheck_560_ = !lean_is_exclusive(v_impl_468_);
if (v_isSharedCheck_560_ == 0)
{
lean_object* v_unused_561_; lean_object* v_unused_562_; 
v_unused_561_ = lean_ctor_get(v_impl_468_, 3);
lean_dec(v_unused_561_);
v_unused_562_ = lean_ctor_get(v_impl_468_, 0);
lean_dec(v_unused_562_);
v___x_551_ = v_impl_468_;
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_r_547_);
lean_inc(v_v_549_);
lean_inc(v_k_548_);
lean_dec(v_impl_468_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_560_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
lean_object* v___x_553_; lean_object* v___x_555_; 
v___x_553_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_547_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 3, v_r_547_);
lean_ctor_set(v___x_551_, 2, v_v_331_);
lean_ctor_set(v___x_551_, 1, v_k_330_);
lean_ctor_set(v___x_551_, 0, v___x_469_);
v___x_555_ = v___x_551_;
goto v_reusejp_554_;
}
else
{
lean_object* v_reuseFailAlloc_559_; 
v_reuseFailAlloc_559_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_559_, 0, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_559_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_559_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_559_, 3, v_r_547_);
lean_ctor_set(v_reuseFailAlloc_559_, 4, v_r_547_);
v___x_555_ = v_reuseFailAlloc_559_;
goto v_reusejp_554_;
}
v_reusejp_554_:
{
lean_object* v___x_557_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v___x_555_);
lean_ctor_set(v___x_335_, 3, v_l_546_);
lean_ctor_set(v___x_335_, 2, v_v_549_);
lean_ctor_set(v___x_335_, 1, v_k_548_);
lean_ctor_set(v___x_335_, 0, v___x_553_);
v___x_557_ = v___x_335_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v___x_553_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_k_548_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v_v_549_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v_l_546_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v___x_555_);
v___x_557_ = v_reuseFailAlloc_558_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
return v___x_557_;
}
}
}
}
else
{
lean_object* v_r_563_; 
v_r_563_ = lean_ctor_get(v_impl_468_, 4);
lean_inc(v_r_563_);
if (!lean_is_scalar(v_r_563_))
{
lean_object* v_k_564_; lean_object* v_v_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_588_; 
lean_inc(v_l_546_);
v_k_564_ = lean_ctor_get(v_impl_468_, 1);
v_v_565_ = lean_ctor_get(v_impl_468_, 2);
v_isSharedCheck_588_ = !lean_is_exclusive(v_impl_468_);
if (v_isSharedCheck_588_ == 0)
{
lean_object* v_unused_589_; lean_object* v_unused_590_; lean_object* v_unused_591_; 
v_unused_589_ = lean_ctor_get(v_impl_468_, 4);
lean_dec(v_unused_589_);
v_unused_590_ = lean_ctor_get(v_impl_468_, 3);
lean_dec(v_unused_590_);
v_unused_591_ = lean_ctor_get(v_impl_468_, 0);
lean_dec(v_unused_591_);
v___x_567_ = v_impl_468_;
v_isShared_568_ = v_isSharedCheck_588_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_v_565_);
lean_inc(v_k_564_);
lean_dec(v_impl_468_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_588_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_k_569_; lean_object* v_v_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_584_; 
v_k_569_ = lean_ctor_get(v_r_563_, 1);
v_v_570_ = lean_ctor_get(v_r_563_, 2);
v_isSharedCheck_584_ = !lean_is_exclusive(v_r_563_);
if (v_isSharedCheck_584_ == 0)
{
lean_object* v_unused_585_; lean_object* v_unused_586_; lean_object* v_unused_587_; 
v_unused_585_ = lean_ctor_get(v_r_563_, 4);
lean_dec(v_unused_585_);
v_unused_586_ = lean_ctor_get(v_r_563_, 3);
lean_dec(v_unused_586_);
v_unused_587_ = lean_ctor_get(v_r_563_, 0);
lean_dec(v_unused_587_);
v___x_572_ = v_r_563_;
v_isShared_573_ = v_isSharedCheck_584_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_v_570_);
lean_inc(v_k_569_);
lean_dec(v_r_563_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_584_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; lean_object* v___x_576_; 
v___x_574_ = lean_unsigned_to_nat(3u);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 4, v_l_546_);
lean_ctor_set(v___x_572_, 3, v_l_546_);
lean_ctor_set(v___x_572_, 2, v_v_565_);
lean_ctor_set(v___x_572_, 1, v_k_564_);
lean_ctor_set(v___x_572_, 0, v___x_469_);
v___x_576_ = v___x_572_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v_k_564_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v_v_565_);
lean_ctor_set(v_reuseFailAlloc_583_, 3, v_l_546_);
lean_ctor_set(v_reuseFailAlloc_583_, 4, v_l_546_);
v___x_576_ = v_reuseFailAlloc_583_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
lean_object* v___x_578_; 
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 4, v_l_546_);
lean_ctor_set(v___x_567_, 2, v_v_331_);
lean_ctor_set(v___x_567_, 1, v_k_330_);
lean_ctor_set(v___x_567_, 0, v___x_469_);
v___x_578_ = v___x_567_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_582_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_582_, 3, v_l_546_);
lean_ctor_set(v_reuseFailAlloc_582_, 4, v_l_546_);
v___x_578_ = v_reuseFailAlloc_582_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_580_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v___x_578_);
lean_ctor_set(v___x_335_, 3, v___x_576_);
lean_ctor_set(v___x_335_, 2, v_v_570_);
lean_ctor_set(v___x_335_, 1, v_k_569_);
lean_ctor_set(v___x_335_, 0, v___x_574_);
v___x_580_ = v___x_335_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_581_; 
v_reuseFailAlloc_581_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_581_, 0, v___x_574_);
lean_ctor_set(v_reuseFailAlloc_581_, 1, v_k_569_);
lean_ctor_set(v_reuseFailAlloc_581_, 2, v_v_570_);
lean_ctor_set(v_reuseFailAlloc_581_, 3, v___x_576_);
lean_ctor_set(v_reuseFailAlloc_581_, 4, v___x_578_);
v___x_580_ = v_reuseFailAlloc_581_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
return v___x_580_;
}
}
}
}
}
}
else
{
lean_object* v___x_592_; lean_object* v___x_594_; 
v___x_592_ = lean_unsigned_to_nat(2u);
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 4, v_r_563_);
lean_ctor_set(v___x_335_, 3, v_impl_468_);
lean_ctor_set(v___x_335_, 0, v___x_592_);
v___x_594_ = v___x_335_;
goto v_reusejp_593_;
}
else
{
lean_object* v_reuseFailAlloc_595_; 
v_reuseFailAlloc_595_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_595_, 0, v___x_592_);
lean_ctor_set(v_reuseFailAlloc_595_, 1, v_k_330_);
lean_ctor_set(v_reuseFailAlloc_595_, 2, v_v_331_);
lean_ctor_set(v_reuseFailAlloc_595_, 3, v_impl_468_);
lean_ctor_set(v_reuseFailAlloc_595_, 4, v_r_563_);
v___x_594_ = v_reuseFailAlloc_595_;
goto v_reusejp_593_;
}
v_reusejp_593_:
{
return v___x_594_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_unsigned_to_nat(1u);
v___x_598_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_598_, 0, v___x_597_);
lean_ctor_set(v___x_598_, 1, v_k_326_);
lean_ctor_set(v___x_598_, 2, v_v_327_);
lean_ctor_set(v___x_598_, 3, v_t_328_);
lean_ctor_set(v___x_598_, 4, v_t_328_);
return v___x_598_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg(lean_object* v_a_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_){
_start:
{
lean_object* v_fst_606_; lean_object* v_snd_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_629_; 
v_fst_606_ = lean_ctor_get(v_a_599_, 0);
v_snd_607_ = lean_ctor_get(v_a_599_, 1);
v_isSharedCheck_629_ = !lean_is_exclusive(v_a_599_);
if (v_isSharedCheck_629_ == 0)
{
v___x_609_ = v_a_599_;
v_isShared_610_ = v_isSharedCheck_629_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_snd_607_);
lean_inc(v_fst_606_);
lean_dec(v_a_599_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_629_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_611_; lean_object* v___y_612_; uint8_t v___y_613_; 
v___x_611_ = lean_st_ref_get(v___y_600_);
lean_inc(v_snd_607_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_611_, v_snd_607_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v___y_612_ = _res.v0;
v___y_613_ = _res.v1;
}
lean_dec(v___x_611_);
if (v___y_613_ == 0)
{
lean_object* v_self_614_; lean_object* v_target_x3f_615_; lean_object* v_idx_616_; lean_object* v___x_617_; 
v_self_614_ = lean_ctor_get(v___y_612_, 0);
lean_inc_ref(v_self_614_);
v_target_x3f_615_ = lean_ctor_get(v___y_612_, 4);
lean_inc(v_target_x3f_615_);
v_idx_616_ = lean_ctor_get(v___y_612_, 7);
lean_inc(v_idx_616_);
lean_dec(v___y_612_);
v___x_617_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(v_idx_616_, v_self_614_, v_fst_606_);
if (lean_obj_tag(v_target_x3f_615_) == 1)
{
lean_object* v_val_618_; lean_object* v___x_620_; 
lean_dec(v_snd_607_);
v_val_618_ = lean_ctor_get(v_target_x3f_615_, 0);
lean_inc(v_val_618_);
lean_dec_ref_known(v_target_x3f_615_, 1);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 1, v_val_618_);
lean_ctor_set(v___x_609_, 0, v___x_617_);
v___x_620_ = v___x_609_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v_val_618_);
v___x_620_ = v_reuseFailAlloc_623_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
v_a_599_ = v___x_620_;
goto _start;
}
}
else
{
lean_object* v___x_625_; 
lean_dec(v_target_x3f_615_);
if (v_isShared_610_ == 0)
{
lean_ctor_set(v___x_609_, 0, v___x_617_);
v___x_625_ = v___x_609_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v___x_617_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v_snd_607_);
v___x_625_ = v_reuseFailAlloc_627_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
uint8_t v_tag_626_; 
v_tag_626_ = 0;
struct lean_results_1 _res = {v___x_625_, v_tag_626_};
return _res;
}
}
}
else
{
uint8_t v_tag_628_; 
lean_del_object(v___x_609_);
lean_dec(v_snd_607_);
lean_dec(v_fst_606_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_612_, v_tag_628_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg___boxed(lean_object* v_a_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_res_637_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg(v_a_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_);
v_res_637_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_637_, 0, _res.v0);
}
lean_dec(v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec(v___y_633_);
lean_dec_ref(v___y_632_);
lean_dec(v___y_631_);
return v_res_637_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0(void){
_start:
{
lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_638_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_639_ = lean_unsigned_to_nat(2u);
v___x_640_ = lean_unsigned_to_nat(89u);
v___x_641_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__1));
v___x_642_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_643_ = l_mkPanicMessageWithDecl(v___x_642_, v___x_641_, v___x_640_, v___x_639_, v___x_638_);
return v___x_643_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon(lean_object* v_lhs_644_, lean_object* v_rhs_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_, lean_object* v_a_653_, lean_object* v_a_654_, lean_object* v_a_655_){
_start:
{
lean_object* v_visited_657_; lean_object* v___x_658_; lean_object* v___y_659_; uint8_t v___y_660_; 
v_visited_657_ = lean_box(1);
v___x_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_658_, 0, v_visited_657_);
lean_ctor_set(v___x_658_, 1, v_lhs_644_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg(v___x_658_, v_a_646_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v_fst_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_678_; 
v_fst_661_ = lean_ctor_get(v___y_659_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___y_659_);
if (v_isSharedCheck_678_ == 0)
{
lean_object* v_unused_679_; 
v_unused_679_ = lean_ctor_get(v___y_659_, 1);
lean_dec(v_unused_679_);
v___x_663_ = v___y_659_;
v_isShared_664_ = v_isSharedCheck_678_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_fst_661_);
lean_dec(v___y_659_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_678_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_665_ = lean_box(0);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v_rhs_645_);
lean_ctor_set(v___x_663_, 0, v___x_665_);
v___x_667_ = v___x_663_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_677_, 1, v_rhs_645_);
v___x_667_ = v_reuseFailAlloc_677_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
lean_object* v___y_668_; uint8_t v___y_669_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg(v_fst_661_, v___x_667_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
lean_dec(v_fst_661_);
if (v___y_669_ == 0)
{
lean_object* v_fst_670_; 
v_fst_670_ = lean_ctor_get(v___y_668_, 0);
lean_inc(v_fst_670_);
lean_dec(v___y_668_);
if (!lean_is_scalar(v_fst_670_))
{
lean_object* v_val_674_; uint8_t v_tag_675_; 
v_val_674_ = lean_ctor_get(v_fst_670_, 0);
lean_inc(v_val_674_);
lean_dec_ref_known(v_fst_670_, 1);
v_tag_675_ = 0;
struct lean_results_1 _res = {v_val_674_, v_tag_675_};
return _res;
}
else
{
lean_object* v___x_671_; 
v___x_671_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___closed__0);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_671_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_, v_a_652_, v_a_653_, v_a_654_, v_a_655_);
}
}
else
{
uint8_t v_tag_676_; 
v_tag_676_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_676_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_680_; 
lean_dec_ref(v_rhs_645_);
v_tag_680_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_680_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon___boxed(lean_object* v_lhs_681_, lean_object* v_rhs_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon(v_lhs_681_, v_rhs_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v_a_692_);
lean_dec_ref(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_a_689_);
lean_dec(v_a_688_);
lean_dec_ref(v_a_687_);
lean_dec(v_a_686_);
lean_dec_ref(v_a_685_);
lean_dec(v_a_684_);
lean_dec(v_a_683_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0(lean_object* v_00_u03b2_695_, lean_object* v_k_696_, lean_object* v_v_697_, lean_object* v_t_698_, lean_object* v_hl_699_){
_start:
{
lean_object* v___x_700_; 
v___x_700_ = l_Std_DTreeMap_Internal_Impl_insert___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__0___redArg(v_k_696_, v_v_697_, v_t_698_);
return v___x_700_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1(lean_object* v_inst_701_, lean_object* v_a_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___redArg(v_a_702_, v___y_703_, v___y_709_, v___y_710_, v___y_711_, v___y_712_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1___boxed(lean_object* v_inst_716_, lean_object* v_a_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__1(v_inst_716_, v_a_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec_ref(v___y_722_);
lean_dec(v___y_721_);
lean_dec_ref(v___y_720_);
lean_dec(v___y_719_);
lean_dec(v___y_718_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2(lean_object* v_00_u03b4_730_, lean_object* v_t_731_, lean_object* v_k_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___redArg(v_t_731_, v_k_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2___boxed(lean_object* v_00_u03b4_734_, lean_object* v_t_735_, lean_object* v_k_736_){
_start:
{
lean_object* v_res_737_; 
v_res_737_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__2(v_00_u03b4_734_, v_t_735_, v_k_736_);
lean_dec(v_k_736_);
lean_dec(v_t_735_);
return v_res_737_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4(lean_object* v___x_738_, lean_object* v_inst_739_, lean_object* v_a_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg(v___x_738_, v_a_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___boxed(lean_object* v___x_754_, lean_object* v_inst_755_, lean_object* v_a_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4(v___x_754_, v_inst_755_, v_a_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_, v___y_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v___y_766_);
lean_dec_ref(v___y_765_);
lean_dec(v___y_764_);
lean_dec_ref(v___y_763_);
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec(v___y_757_);
lean_dec(v___x_754_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop(lean_object* v_info_769_, lean_object* v_lhs_770_, lean_object* v_rhs_771_, lean_object* v_i_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_, lean_object* v_a_780_, lean_object* v_a_781_, lean_object* v_a_782_){
_start:
{
uint8_t v___x_784_; 
v___x_784_ = l_Lean_Expr_isApp(v_lhs_770_);
if (v___x_784_ == 0)
{
uint8_t v___x_785_; uint8_t v_tag_786_; lean_object* v___x_787_; 
lean_dec(v_i_772_);
lean_dec_ref(v_rhs_771_);
lean_dec_ref(v_lhs_770_);
v___x_785_ = 1;
v_tag_786_ = 0;
v___x_787_ = lean_box(v___x_785_);
struct lean_results_1 _res = {v___x_787_, v_tag_786_};
return _res;
}
else
{
lean_object* v_a_u2081_788_; lean_object* v_a_u2082_789_; lean_object* v___x_790_; lean_object* v_i_791_; lean_object* v___y_793_; lean_object* v___y_794_; lean_object* v___y_795_; lean_object* v___y_796_; lean_object* v___y_797_; lean_object* v___y_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; size_t v___x_807_; size_t v___x_808_; uint8_t v___x_809_; 
v_a_u2081_788_ = l_Lean_Expr_appArg_x21(v_lhs_770_);
v_a_u2082_789_ = l_Lean_Expr_appArg_x21(v_rhs_771_);
v___x_790_ = lean_unsigned_to_nat(1u);
v_i_791_ = lean_nat_sub(v_i_772_, v___x_790_);
lean_dec(v_i_772_);
v___x_807_ = lean_ptr_addr(v_a_u2081_788_);
lean_dec_ref(v_a_u2081_788_);
v___x_808_ = lean_ptr_addr(v_a_u2082_789_);
lean_dec_ref(v_a_u2082_789_);
v___x_809_ = lean_usize_dec_eq(v___x_807_, v___x_808_);
if (v___x_809_ == 0)
{
lean_object* v___x_810_; uint8_t v___x_811_; 
v___x_810_ = lean_array_get_size(v_info_769_);
v___x_811_ = lean_nat_dec_lt(v_i_791_, v___x_810_);
if (v___x_811_ == 0)
{
uint8_t v_tag_812_; lean_object* v___x_813_; 
lean_dec(v_i_791_);
lean_dec_ref(v_rhs_771_);
lean_dec_ref(v_lhs_770_);
v_tag_812_ = 0;
v___x_813_ = lean_box(v___x_811_);
struct lean_results_1 _res = {v___x_813_, v_tag_812_};
return _res;
}
else
{
lean_object* v___x_814_; uint8_t v_hasFwdDeps_815_; 
v___x_814_ = lean_array_fget_borrowed(v_info_769_, v_i_791_);
v_hasFwdDeps_815_ = lean_ctor_get_uint8(v___x_814_, sizeof(void*)*1 + 1);
if (v_hasFwdDeps_815_ == 0)
{
v___y_793_ = v_a_773_;
v___y_794_ = v_a_774_;
v___y_795_ = v_a_775_;
v___y_796_ = v_a_776_;
v___y_797_ = v_a_777_;
v___y_798_ = v_a_778_;
v___y_799_ = v_a_779_;
v___y_800_ = v_a_780_;
v___y_801_ = v_a_781_;
v___y_802_ = v_a_782_;
goto v___jp_792_;
}
else
{
uint8_t v_tag_816_; lean_object* v___x_817_; 
lean_dec(v_i_791_);
lean_dec_ref(v_rhs_771_);
lean_dec_ref(v_lhs_770_);
v_tag_816_ = 0;
v___x_817_ = lean_box(v___x_809_);
struct lean_results_1 _res = {v___x_817_, v_tag_816_};
return _res;
}
}
}
else
{
v___y_793_ = v_a_773_;
v___y_794_ = v_a_774_;
v___y_795_ = v_a_775_;
v___y_796_ = v_a_776_;
v___y_797_ = v_a_777_;
v___y_798_ = v_a_778_;
v___y_799_ = v_a_779_;
v___y_800_ = v_a_780_;
v___y_801_ = v_a_781_;
v___y_802_ = v_a_782_;
goto v___jp_792_;
}
v___jp_792_:
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = l_Lean_Expr_appFn_x21(v_lhs_770_);
lean_dec_ref(v_lhs_770_);
v___x_804_ = l_Lean_Expr_appFn_x21(v_rhs_771_);
lean_dec_ref(v_rhs_771_);
v_lhs_770_ = v___x_803_;
v_rhs_771_ = v___x_804_;
v_i_772_ = v_i_791_;
v_a_773_ = v___y_793_;
v_a_774_ = v___y_794_;
v_a_775_ = v___y_795_;
v_a_776_ = v___y_796_;
v_a_777_ = v___y_797_;
v_a_778_ = v___y_798_;
v_a_779_ = v___y_799_;
v_a_780_ = v___y_800_;
v_a_781_ = v___y_801_;
v_a_782_ = v___y_802_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop___boxed(lean_object* v_info_818_, lean_object* v_lhs_819_, lean_object* v_rhs_820_, lean_object* v_i_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop(v_info_818_, v_lhs_819_, v_rhs_820_, v_i_821_, v_a_822_, v_a_823_, v_a_824_, v_a_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
lean_dec(v_a_831_);
lean_dec_ref(v_a_830_);
lean_dec(v_a_829_);
lean_dec_ref(v_a_828_);
lean_dec(v_a_827_);
lean_dec_ref(v_a_826_);
lean_dec(v_a_825_);
lean_dec_ref(v_a_824_);
lean_dec(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_info_818_);
return v_res_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget(lean_object* v_lhs_834_, lean_object* v_rhs_835_, lean_object* v_f_836_, lean_object* v_g_837_, lean_object* v_numArgs_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
size_t v___x_850_; size_t v___x_851_; uint8_t v___x_852_; 
v___x_850_ = lean_ptr_addr(v_f_836_);
v___x_851_ = lean_ptr_addr(v_g_837_);
v___x_852_ = lean_usize_dec_eq(v___x_850_, v___x_851_);
if (v___x_852_ == 0)
{
uint8_t v_tag_853_; lean_object* v___x_854_; 
lean_dec(v_numArgs_838_);
lean_dec_ref(v_f_836_);
lean_dec_ref(v_rhs_835_);
lean_dec_ref(v_lhs_834_);
v_tag_853_ = 0;
v___x_854_ = lean_box(v___x_852_);
struct lean_results_1 _res = {v___x_854_, v_tag_853_};
return _res;
}
else
{
lean_object* v___x_855_; lean_object* v___y_856_; uint8_t v___y_857_; 
v___x_855_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_836_, v___x_855_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
v___y_856_ = _res.v0;
v___y_857_ = _res.v1;
}
if (v___y_857_ == 0)
{
lean_object* v_paramInfo_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
v_paramInfo_858_ = lean_ctor_get(v___y_856_, 0);
lean_inc_ref(v_paramInfo_858_);
lean_dec(v___y_856_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget_loop(v_paramInfo_858_, v_lhs_834_, v_rhs_835_, v_numArgs_838_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
lean_dec_ref(v_paramInfo_858_);
struct lean_results_1 _res = {v___y_859_, v___y_860_};
return _res;
}
else
{
uint8_t v_tag_861_; 
lean_dec(v_numArgs_838_);
lean_dec_ref(v_rhs_835_);
lean_dec_ref(v_lhs_834_);
v_tag_861_ = 1;
struct lean_results_1 _res = {v___y_856_, v_tag_861_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget___boxed(lean_object* v_lhs_862_, lean_object* v_rhs_863_, lean_object* v_f_864_, lean_object* v_g_865_, lean_object* v_numArgs_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_){
_start:
{
lean_object* v_res_878_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget(v_lhs_862_, v_rhs_863_, v_f_864_, v_g_865_, v_numArgs_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_, v_a_875_, v_a_876_);
v_res_878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_878_, 0, _res.v0);
}
lean_dec(v_a_876_);
lean_dec_ref(v_a_875_);
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec(v_a_868_);
lean_dec(v_a_867_);
lean_dec_ref(v_g_865_);
return v_res_878_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(lean_object* v_msg_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_){
_start:
{
lean_object* v___x_891_; lean_object* v___x_88020__overap_892_; lean_object* v___x_893_; 
v___x_891_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__3___closed__0);
v___x_88020__overap_892_ = lean_panic_fn_borrowed(v___x_891_, v_msg_879_);
lean_inc(v___y_889_);
lean_inc_ref(v___y_888_);
lean_inc(v___y_887_);
lean_inc_ref(v___y_886_);
lean_inc(v___y_885_);
lean_inc_ref(v___y_884_);
lean_inc(v___y_883_);
lean_inc_ref(v___y_882_);
lean_inc(v___y_881_);
lean_inc(v___y_880_);
v___x_893_ = lean_apply_11(v___x_88020__overap_892_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_, v___y_888_, v___y_889_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_893_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_893_);
lean_dec_ref(v___x_893_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5___boxed(lean_object* v_msg_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(v_msg_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v___y_904_);
lean_dec_ref(v___y_903_);
lean_dec(v___y_902_);
lean_dec_ref(v___y_901_);
lean_dec(v___y_900_);
lean_dec_ref(v___y_899_);
lean_dec(v___y_898_);
lean_dec_ref(v___y_897_);
lean_dec(v___y_896_);
lean_dec(v___y_895_);
return v_res_906_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3(void){
_start:
{
lean_object* v___x_912_; lean_object* v___x_913_; 
v___x_912_ = l_Lean_maxRecDepthErrorMessage;
v___x_913_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_913_, 0, v___x_912_);
return v___x_913_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4(void){
_start:
{
lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_914_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__3);
v___x_915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
return v___x_915_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_916_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__4);
v___x_917_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__2));
v___x_918_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_917_);
lean_ctor_set(v___x_918_, 1, v___x_916_);
return v___x_918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(lean_object* v_ref_919_){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; uint8_t v_tag_923_; 
v___x_921_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___closed__5);
v___x_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_922_, 0, v_ref_919_);
lean_ctor_set(v___x_922_, 1, v___x_921_);
v_tag_923_ = 1;
struct lean_results_1 _res = {v___x_922_, v_tag_923_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg___boxed(lean_object* v_ref_924_, lean_object* v___y_925_){
_start:
{
lean_object* v_res_926_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(v_ref_924_);
v_res_926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_926_, 0, _res.v0);
}
return v_res_926_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0(void){
_start:
{
lean_object* v___x_927_; 
v___x_927_ = l_Array_instInhabited___redArg();
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1(lean_object* v_msg_928_){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1___closed__0);
v___x_930_ = lean_panic_fn_borrowed(v___x_929_, v_msg_928_);
return v___x_930_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0(void){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = lean_cstr_to_nat("18446744073709551616");
return v___x_931_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_935_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__3));
v___x_936_ = lean_unsigned_to_nat(4u);
v___x_937_ = lean_unsigned_to_nat(1290u);
v___x_938_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__2));
v___x_939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__1));
v___x_940_ = l_mkPanicMessageWithDecl(v___x_939_, v___x_938_, v___x_937_, v___x_936_, v___x_935_);
return v___x_940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0(lean_object* v_lhs_943_, uint8_t v___x_944_, uint8_t v___x_945_, lean_object* v_numArgs_946_, lean_object* v_rhs_947_, lean_object* v_x_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
lean_object* v___y_961_; lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_971_ = lean_unsigned_to_nat(0u);
v___x_972_ = lean_nat_dec_eq(v_numArgs_946_, v___x_971_);
if (v___x_972_ == 0)
{
lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_973_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__0);
v___x_974_ = lean_nat_dec_lt(v_numArgs_946_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; lean_object* v___x_976_; 
v___x_975_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__4);
v___x_976_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__1(v___x_975_);
v___y_961_ = v___x_976_;
goto v___jp_960_;
}
else
{
uint64_t v_n_977_; lean_object* v___x_978_; 
v_n_977_ = lean_uint64_of_nat(v_numArgs_946_);
v___x_978_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_977_, v_n_977_, v_rhs_947_);
v___y_961_ = v___x_978_;
goto v___jp_960_;
}
}
else
{
lean_object* v___x_979_; 
v___x_979_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___closed__5));
v___y_961_ = v___x_979_;
goto v___jp_960_;
}
v___jp_960_:
{
lean_object* v___x_962_; lean_object* v___y_963_; uint8_t v___y_964_; 
lean_inc_ref(v_x_948_);
v___x_962_ = l_Lean_mkAppN(v_x_948_, v___y_961_);
lean_dec_ref(v___y_961_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v_lhs_943_, v___x_962_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v___y_963_ = _res.v0;
v___y_964_ = _res.v1;
}
if (v___y_964_ == 0)
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; uint8_t v___x_968_; lean_object* v___y_969_; uint8_t v___y_970_; 
v___x_965_ = lean_unsigned_to_nat(1u);
v___x_966_ = lean_mk_empty_array_with_capacity(v___x_965_);
v___x_967_ = lean_array_push(v___x_966_, v_x_948_);
v___x_968_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_967_, v___y_963_, v___x_944_, v___x_945_, v___x_944_, v___x_945_, v___x_968_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
lean_dec_ref(v___x_967_);
struct lean_results_1 _res = {v___y_969_, v___y_970_};
return _res;
}
else
{
lean_dec_ref(v_x_948_);
struct lean_results_1 _res = {v___y_963_, v___y_964_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___boxed(lean_object** _args){
lean_object* v_lhs_980_ = _args[0];
lean_object* v___x_981_ = _args[1];
lean_object* v___x_982_ = _args[2];
lean_object* v_numArgs_983_ = _args[3];
lean_object* v_rhs_984_ = _args[4];
lean_object* v_x_985_ = _args[5];
lean_object* v___y_986_ = _args[6];
lean_object* v___y_987_ = _args[7];
lean_object* v___y_988_ = _args[8];
lean_object* v___y_989_ = _args[9];
lean_object* v___y_990_ = _args[10];
lean_object* v___y_991_ = _args[11];
lean_object* v___y_992_ = _args[12];
lean_object* v___y_993_ = _args[13];
lean_object* v___y_994_ = _args[14];
lean_object* v___y_995_ = _args[15];
lean_object* v___y_996_ = _args[16];
_start:
{
uint8_t v___x_94462__boxed_997_; uint8_t v___x_94463__boxed_998_; lean_object* v_res_999_; 
v___x_94462__boxed_997_ = lean_unbox(v___x_981_);
v___x_94463__boxed_998_ = lean_unbox(v___x_982_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0(v_lhs_980_, v___x_94462__boxed_997_, v___x_94463__boxed_998_, v_numArgs_983_, v_rhs_984_, v_x_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
v_res_999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_999_, 0, _res.v0);
}
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
lean_dec(v___y_993_);
lean_dec_ref(v___y_992_);
lean_dec(v___y_991_);
lean_dec_ref(v___y_990_);
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v_rhs_984_);
lean_dec(v_numArgs_983_);
return v_res_999_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0(lean_object* v_k_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v_b_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v___x_1013_; 
lean_inc(v___y_1011_);
lean_inc_ref(v___y_1010_);
lean_inc(v___y_1009_);
lean_inc_ref(v___y_1008_);
lean_inc(v___y_1006_);
lean_inc_ref(v___y_1005_);
lean_inc(v___y_1004_);
lean_inc_ref(v___y_1003_);
lean_inc(v___y_1002_);
lean_inc(v___y_1001_);
v___x_1013_ = lean_apply_12(v_k_1000_, v_b_1007_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1008_, v___y_1009_, v___y_1010_, v___y_1011_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1013_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1013_);
lean_dec_ref(v___x_1013_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0___boxed(lean_object* v_k_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v_b_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
lean_object* v_res_1027_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0(v_k_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v_b_1021_, v___y_1022_, v___y_1023_, v___y_1024_, v___y_1025_);
v_res_1027_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1027_, 0, _res.v0);
}
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
lean_dec_ref(v___y_1022_);
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec(v___y_1016_);
lean_dec(v___y_1015_);
return v_res_1027_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg(lean_object* v_name_1028_, uint8_t v_bi_1029_, lean_object* v_type_1030_, lean_object* v_k_1031_, uint8_t v_kind_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v___f_1044_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
lean_inc(v___y_1038_);
lean_inc_ref(v___y_1037_);
lean_inc(v___y_1036_);
lean_inc_ref(v___y_1035_);
lean_inc(v___y_1034_);
lean_inc(v___y_1033_);
v___f_1044_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_1044_, 0, v_k_1031_);
lean_closure_set(v___f_1044_, 1, v___y_1033_);
lean_closure_set(v___f_1044_, 2, v___y_1034_);
lean_closure_set(v___f_1044_, 3, v___y_1035_);
lean_closure_set(v___f_1044_, 4, v___y_1036_);
lean_closure_set(v___f_1044_, 5, v___y_1037_);
lean_closure_set(v___f_1044_, 6, v___y_1038_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1028_, v_bi_1029_, v_type_1030_, v___f_1044_, v_kind_1032_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
struct lean_results_1 _res = {v___y_1045_, v___y_1046_};
return _res;
}
else
{
uint8_t v_tag_1047_; 
v_tag_1047_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1047_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg___boxed(lean_object* v_name_1048_, lean_object* v_bi_1049_, lean_object* v_type_1050_, lean_object* v_k_1051_, lean_object* v_kind_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_){
_start:
{
uint8_t v_bi_boxed_1064_; uint8_t v_kind_boxed_1065_; lean_object* v_res_1066_; 
v_bi_boxed_1064_ = lean_unbox(v_bi_1049_);
v_kind_boxed_1065_ = lean_unbox(v_kind_1052_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg(v_name_1048_, v_bi_boxed_1064_, v_type_1050_, v_k_1051_, v_kind_boxed_1065_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_);
v_res_1066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1066_, 0, _res.v0);
}
lean_dec(v___y_1062_);
lean_dec_ref(v___y_1061_);
lean_dec(v___y_1060_);
lean_dec_ref(v___y_1059_);
lean_dec(v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec(v___y_1053_);
return v_res_1066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg(lean_object* v_name_1067_, lean_object* v_type_1068_, lean_object* v_k_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
uint8_t v___x_1081_; uint8_t v___x_1082_; 
v___x_1081_ = 0;
v___x_1082_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg(v_name_1067_, v___x_1081_, v_type_1068_, v_k_1069_, v___x_1082_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg___boxed(lean_object* v_name_1085_, lean_object* v_type_1086_, lean_object* v_k_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg(v_name_1085_, v_type_1086_, v_k_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1099_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec(v___y_1088_);
return v_res_1099_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_spec__14(lean_object* v_msg_1100_){
_start:
{
lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1101_ = l_Lean_instInhabitedExpr;
v___x_1102_ = lean_panic_fn_borrowed(v___x_1101_, v_msg_1100_);
return v___x_1102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17(lean_object* v_msgData_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v___x_1109_; lean_object* v_env_1110_; uint8_t v___x_1111_; lean_object* v_env_1112_; lean_object* v___x_1113_; lean_object* v_toCold_1114_; lean_object* v_mctx_1115_; lean_object* v_lctx_1116_; lean_object* v_options_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; uint8_t v_tag_1120_; 
v___x_1109_ = lean_st_ref_get(v___y_1107_);
v_env_1110_ = lean_ctor_get(v___x_1109_, 0);
lean_inc_ref(v_env_1110_);
lean_dec(v___x_1109_);
v___x_1111_ = 0;
v_env_1112_ = l_Lean_Environment_setRecordingDeps(v_env_1110_, v___x_1111_);
v___x_1113_ = lean_st_ref_get(v___y_1105_);
v_toCold_1114_ = lean_ctor_get(v___y_1106_, 0);
v_mctx_1115_ = lean_ctor_get(v___x_1113_, 0);
lean_inc_ref(v_mctx_1115_);
lean_dec(v___x_1113_);
v_lctx_1116_ = lean_ctor_get(v___y_1104_, 2);
v_options_1117_ = lean_ctor_get(v_toCold_1114_, 2);
lean_inc_ref(v_options_1117_);
lean_inc_ref(v_lctx_1116_);
v___x_1118_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1118_, 0, v_env_1112_);
lean_ctor_set(v___x_1118_, 1, v_mctx_1115_);
lean_ctor_set(v___x_1118_, 2, v_lctx_1116_);
lean_ctor_set(v___x_1118_, 3, v_options_1117_);
v___x_1119_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1118_);
lean_ctor_set(v___x_1119_, 1, v_msgData_1103_);
v_tag_1120_ = 0;
struct lean_results_1 _res = {v___x_1119_, v_tag_1120_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17___boxed(lean_object* v_msgData_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17(v_msgData_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
return v_res_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(lean_object* v_msg_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_){
_start:
{
lean_object* v_ref_1134_; lean_object* v___y_1135_; uint8_t v___y_1136_; lean_object* v___x_1137_; uint8_t v_tag_1138_; 
v_ref_1134_ = lean_ctor_get(v___y_1131_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11_spec__17(v_msg_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
lean_inc(v_ref_1134_);
v___x_1137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1137_, 0, v_ref_1134_);
lean_ctor_set(v___x_1137_, 1, v___y_1135_);
v_tag_1138_ = 1;
struct lean_results_1 _res = {v___x_1137_, v_tag_1138_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg___boxed(lean_object* v_msg_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_){
_start:
{
lean_object* v_res_1145_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(v_msg_1139_, v___y_1140_, v___y_1141_, v___y_1142_, v___y_1143_);
v_res_1145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1145_, 0, _res.v0);
}
lean_dec(v___y_1143_);
lean_dec_ref(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec_ref(v___y_1140_);
return v_res_1145_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1147_; lean_object* v___x_1148_; 
v___x_1147_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__0));
v___x_1148_ = l_Lean_stringToMessageData(v___x_1147_);
return v___x_1148_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__2));
v___x_1151_ = l_Lean_stringToMessageData(v___x_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0(lean_object* v_lhs_1152_, lean_object* v_rhs_1153_, lean_object* v_00_u03b1_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1166_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__1);
v___x_1167_ = l_Lean_indentExpr(v_lhs_1152_);
v___x_1168_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1166_);
lean_ctor_set(v___x_1168_, 1, v___x_1167_);
v___x_1169_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___closed__3);
v___x_1170_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1168_);
lean_ctor_set(v___x_1170_, 1, v___x_1169_);
v___x_1171_ = l_Lean_indentExpr(v_rhs_1153_);
v___x_1172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(v___x_1172_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0___boxed(lean_object* v_lhs_1175_, lean_object* v_rhs_1176_, lean_object* v_00_u03b1_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_){
_start:
{
lean_object* v_res_1189_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0(v_lhs_1175_, v_rhs_1176_, v_00_u03b1_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_);
v_res_1189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1189_, 0, _res.v0);
}
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec(v___y_1178_);
return v_res_1189_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2(void){
_start:
{
lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; 
v___x_1192_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__1));
v___x_1193_ = lean_unsigned_to_nat(4u);
v___x_1194_ = lean_unsigned_to_nat(198u);
v___x_1195_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__0));
v___x_1196_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1197_ = l_mkPanicMessageWithDecl(v___x_1196_, v___x_1195_, v___x_1194_, v___x_1193_, v___x_1192_);
return v___x_1197_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2(void){
_start:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1200_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__1));
v___x_1201_ = lean_unsigned_to_nat(4u);
v___x_1202_ = lean_unsigned_to_nat(319u);
v___x_1203_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__0));
v___x_1204_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1205_ = l_mkPanicMessageWithDecl(v___x_1204_, v___x_1203_, v___x_1202_, v___x_1201_, v___x_1200_);
return v___x_1205_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1(void){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1207_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1208_ = lean_unsigned_to_nat(36u);
v___x_1209_ = lean_unsigned_to_nat(153u);
v___x_1210_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0));
v___x_1211_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1212_ = l_mkPanicMessageWithDecl(v___x_1211_, v___x_1210_, v___x_1209_, v___x_1208_, v___x_1207_);
return v___x_1212_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2(void){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1213_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1214_ = lean_unsigned_to_nat(34u);
v___x_1215_ = lean_unsigned_to_nat(154u);
v___x_1216_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0));
v___x_1217_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1218_ = l_mkPanicMessageWithDecl(v___x_1217_, v___x_1216_, v___x_1215_, v___x_1214_, v___x_1213_);
return v___x_1218_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4(void){
_start:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; 
v___x_1220_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__3));
v___x_1221_ = lean_unsigned_to_nat(4u);
v___x_1222_ = lean_unsigned_to_nat(155u);
v___x_1223_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__0));
v___x_1224_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1225_ = l_mkPanicMessageWithDecl(v___x_1224_, v___x_1223_, v___x_1222_, v___x_1221_, v___x_1220_);
return v___x_1225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkEqCongrSymmProof(lean_object* v_lhs_1238_, lean_object* v_rhs_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_, lean_object* v_a_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v___y_1252_; lean_object* v___y_1253_; lean_object* v___y_1254_; lean_object* v___y_1255_; lean_object* v___y_1256_; lean_object* v___y_1257_; lean_object* v___y_1258_; lean_object* v___y_1259_; lean_object* v___y_1260_; lean_object* v___y_1261_; lean_object* v___y_1266_; lean_object* v___y_1267_; lean_object* v___y_1268_; lean_object* v___y_1269_; lean_object* v___y_1270_; lean_object* v___y_1271_; lean_object* v___y_1272_; lean_object* v___y_1273_; lean_object* v___y_1274_; lean_object* v___y_1275_; lean_object* v___y_1280_; lean_object* v_toCold_1284_; lean_object* v_currRecDepth_1285_; lean_object* v_ref_1286_; uint16_t v_optionFlags_1287_; uint8_t v_suppressElabErrors_1288_; uint8_t v_checkDeprecated_1289_; uint8_t v_isRecordingDeps_1290_; lean_object* v_maxRecDepth_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; lean_object* v___x_1344_; uint8_t v___x_1345_; 
v_toCold_1284_ = lean_ctor_get(v_a_1248_, 0);
v_currRecDepth_1285_ = lean_ctor_get(v_a_1248_, 1);
v_ref_1286_ = lean_ctor_get(v_a_1248_, 2);
v_optionFlags_1287_ = lean_ctor_get_uint16(v_a_1248_, sizeof(void*)*3);
v_suppressElabErrors_1288_ = lean_ctor_get_uint8(v_a_1248_, sizeof(void*)*3 + 2);
v_checkDeprecated_1289_ = lean_ctor_get_uint8(v_a_1248_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1290_ = lean_ctor_get_uint8(v_a_1248_, sizeof(void*)*3 + 4);
v_maxRecDepth_1291_ = lean_ctor_get(v_toCold_1284_, 3);
v___x_1292_ = l_Lean_Expr_cleanupAnnotations(v_lhs_1238_);
v___x_1293_ = l_Lean_Expr_isApp(v___x_1292_);
v___x_1344_ = lean_unsigned_to_nat(0u);
v___x_1345_ = lean_nat_dec_eq(v_maxRecDepth_1291_, v___x_1344_);
if (v___x_1345_ == 0)
{
uint8_t v___x_1346_; 
v___x_1346_ = lean_nat_dec_eq(v_currRecDepth_1285_, v_maxRecDepth_1291_);
if (v___x_1346_ == 0)
{
goto v___jp_1294_;
}
else
{
lean_dec_ref(v___x_1292_);
lean_inc(v_ref_1286_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(v_ref_1286_);
}
}
else
{
goto v___jp_1294_;
}
v___jp_1251_:
{
lean_object* v___x_1262_; lean_object* v___y_1263_; uint8_t v___y_1264_; 
v___x_1262_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1, &l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1_once, _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1262_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
v___y_1263_ = _res.v0;
v___y_1264_ = _res.v1;
}
lean_dec_ref(v___y_1260_);
struct lean_results_1 _res = {v___y_1263_, v___y_1264_};
return _res;
}
v___jp_1265_:
{
lean_object* v___x_1276_; lean_object* v___y_1277_; uint8_t v___y_1278_; 
v___x_1276_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2, &l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2_once, _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1276_, v___y_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
v___y_1277_ = _res.v0;
v___y_1278_ = _res.v1;
}
lean_dec_ref(v___y_1274_);
struct lean_results_1 _res = {v___y_1277_, v___y_1278_};
return _res;
}
v___jp_1279_:
{
lean_object* v___x_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v___x_1281_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4, &l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4_once, _init_l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1281_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v___y_1280_, v_a_1249_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
lean_dec_ref(v___y_1280_);
struct lean_results_1 _res = {v___y_1282_, v___y_1283_};
return _res;
}
v___jp_1294_:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1295_ = lean_unsigned_to_nat(1u);
v___x_1296_ = lean_nat_add(v_currRecDepth_1285_, v___x_1295_);
lean_inc(v_ref_1286_);
lean_inc_ref(v_toCold_1284_);
v___x_1297_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1297_, 0, v_toCold_1284_);
lean_ctor_set(v___x_1297_, 1, v___x_1296_);
lean_ctor_set(v___x_1297_, 2, v_ref_1286_);
lean_ctor_set_uint16(v___x_1297_, sizeof(void*)*3, v_optionFlags_1287_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 2, v_suppressElabErrors_1288_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 3, v_checkDeprecated_1289_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 4, v_isRecordingDeps_1290_);
if (v___x_1293_ == 0)
{
lean_dec_ref(v___x_1292_);
v___y_1252_ = v_a_1240_;
v___y_1253_ = v_a_1241_;
v___y_1254_ = v_a_1242_;
v___y_1255_ = v_a_1243_;
v___y_1256_ = v_a_1244_;
v___y_1257_ = v_a_1245_;
v___y_1258_ = v_a_1246_;
v___y_1259_ = v_a_1247_;
v___y_1260_ = v___x_1297_;
v___y_1261_ = v_a_1249_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1298_; uint8_t v___x_1299_; 
v___x_1298_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1292_);
v___x_1299_ = l_Lean_Expr_isApp(v___x_1298_);
if (v___x_1299_ == 0)
{
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1252_ = v_a_1240_;
v___y_1253_ = v_a_1241_;
v___y_1254_ = v_a_1242_;
v___y_1255_ = v_a_1243_;
v___y_1256_ = v_a_1244_;
v___y_1257_ = v_a_1245_;
v___y_1258_ = v_a_1246_;
v___y_1259_ = v_a_1247_;
v___y_1260_ = v___x_1297_;
v___y_1261_ = v_a_1249_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1300_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1298_);
v___x_1301_ = l_Lean_Expr_isApp(v___x_1300_);
if (v___x_1301_ == 0)
{
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1252_ = v_a_1240_;
v___y_1253_ = v_a_1241_;
v___y_1254_ = v_a_1242_;
v___y_1255_ = v_a_1243_;
v___y_1256_ = v_a_1244_;
v___y_1257_ = v_a_1245_;
v___y_1258_ = v_a_1246_;
v___y_1259_ = v_a_1247_;
v___y_1260_ = v___x_1297_;
v___y_1261_ = v_a_1249_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1302_; lean_object* v___x_1303_; uint8_t v___x_1304_; 
v___x_1302_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1300_);
v___x_1303_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1));
v___x_1304_ = l_Lean_Expr_isConstOf(v___x_1302_, v___x_1303_);
if (v___x_1304_ == 0)
{
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1252_ = v_a_1240_;
v___y_1253_ = v_a_1241_;
v___y_1254_ = v_a_1242_;
v___y_1255_ = v_a_1243_;
v___y_1256_ = v_a_1244_;
v___y_1257_ = v_a_1245_;
v___y_1258_ = v_a_1246_;
v___y_1259_ = v_a_1247_;
v___y_1260_ = v___x_1297_;
v___y_1261_ = v_a_1249_;
goto v___jp_1251_;
}
else
{
lean_object* v___x_1305_; uint8_t v___x_1306_; 
v___x_1305_ = l_Lean_Expr_cleanupAnnotations(v_rhs_1239_);
v___x_1306_ = l_Lean_Expr_isApp(v___x_1305_);
if (v___x_1306_ == 0)
{
lean_dec_ref(v___x_1305_);
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1266_ = v_a_1240_;
v___y_1267_ = v_a_1241_;
v___y_1268_ = v_a_1242_;
v___y_1269_ = v_a_1243_;
v___y_1270_ = v_a_1244_;
v___y_1271_ = v_a_1245_;
v___y_1272_ = v_a_1246_;
v___y_1273_ = v_a_1247_;
v___y_1274_ = v___x_1297_;
v___y_1275_ = v_a_1249_;
goto v___jp_1265_;
}
else
{
lean_object* v___x_1307_; uint8_t v___x_1308_; 
v___x_1307_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1305_);
v___x_1308_ = l_Lean_Expr_isApp(v___x_1307_);
if (v___x_1308_ == 0)
{
lean_dec_ref(v___x_1307_);
lean_dec_ref(v___x_1305_);
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1266_ = v_a_1240_;
v___y_1267_ = v_a_1241_;
v___y_1268_ = v_a_1242_;
v___y_1269_ = v_a_1243_;
v___y_1270_ = v_a_1244_;
v___y_1271_ = v_a_1245_;
v___y_1272_ = v_a_1246_;
v___y_1273_ = v_a_1247_;
v___y_1274_ = v___x_1297_;
v___y_1275_ = v_a_1249_;
goto v___jp_1265_;
}
else
{
lean_object* v___x_1309_; uint8_t v___x_1310_; 
v___x_1309_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1307_);
v___x_1310_ = l_Lean_Expr_isApp(v___x_1309_);
if (v___x_1310_ == 0)
{
lean_dec_ref(v___x_1309_);
lean_dec_ref(v___x_1307_);
lean_dec_ref(v___x_1305_);
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1266_ = v_a_1240_;
v___y_1267_ = v_a_1241_;
v___y_1268_ = v_a_1242_;
v___y_1269_ = v_a_1243_;
v___y_1270_ = v_a_1244_;
v___y_1271_ = v_a_1245_;
v___y_1272_ = v_a_1246_;
v___y_1273_ = v_a_1247_;
v___y_1274_ = v___x_1297_;
v___y_1275_ = v_a_1249_;
goto v___jp_1265_;
}
else
{
lean_object* v___x_1311_; uint8_t v___x_1312_; 
v___x_1311_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1309_);
v___x_1312_ = l_Lean_Expr_isConstOf(v___x_1311_, v___x_1303_);
lean_dec_ref(v___x_1311_);
if (v___x_1312_ == 0)
{
lean_dec_ref(v___x_1309_);
lean_dec_ref(v___x_1307_);
lean_dec_ref(v___x_1305_);
lean_dec_ref(v___x_1302_);
lean_dec_ref(v___x_1300_);
lean_dec_ref(v___x_1298_);
lean_dec_ref(v___x_1292_);
v___y_1266_ = v_a_1240_;
v___y_1267_ = v_a_1241_;
v___y_1268_ = v_a_1242_;
v___y_1269_ = v_a_1243_;
v___y_1270_ = v_a_1244_;
v___y_1271_ = v_a_1245_;
v___y_1272_ = v_a_1246_;
v___y_1273_ = v_a_1247_;
v___y_1274_ = v___x_1297_;
v___y_1275_ = v_a_1249_;
goto v___jp_1265_;
}
else
{
lean_object* v_arg_1313_; lean_object* v_arg_1314_; lean_object* v_arg_1315_; lean_object* v_arg_1316_; lean_object* v_arg_1317_; lean_object* v_arg_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; uint8_t v___x_1321_; 
v_arg_1313_ = lean_ctor_get(v___x_1292_, 1);
lean_inc_ref(v_arg_1313_);
lean_dec_ref(v___x_1292_);
v_arg_1314_ = lean_ctor_get(v___x_1298_, 1);
lean_inc_ref(v_arg_1314_);
lean_dec_ref(v___x_1298_);
v_arg_1315_ = lean_ctor_get(v___x_1300_, 1);
lean_inc_ref(v_arg_1315_);
lean_dec_ref(v___x_1300_);
v_arg_1316_ = lean_ctor_get(v___x_1305_, 1);
lean_inc_ref(v_arg_1316_);
lean_dec_ref(v___x_1305_);
v_arg_1317_ = lean_ctor_get(v___x_1307_, 1);
lean_inc_ref(v_arg_1317_);
lean_dec_ref(v___x_1307_);
v_arg_1318_ = lean_ctor_get(v___x_1309_, 1);
lean_inc_ref(v_arg_1318_);
lean_dec_ref(v___x_1309_);
v___x_1319_ = lean_st_ref_get(v_a_1240_);
v___x_1320_ = lean_st_ref_get(v_a_1240_);
v___x_1321_ = l_Lean_Meta_Grind_Goal_hasSameRoot(v___x_1319_, v_arg_1314_, v_arg_1316_);
lean_dec(v___x_1319_);
if (v___x_1321_ == 0)
{
lean_dec(v___x_1320_);
lean_dec_ref(v_arg_1318_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
lean_dec_ref(v___x_1302_);
v___y_1280_ = v___x_1297_;
goto v___jp_1279_;
}
else
{
uint8_t v___x_1322_; 
v___x_1322_ = l_Lean_Meta_Grind_Goal_hasSameRoot(v___x_1320_, v_arg_1313_, v_arg_1317_);
lean_dec(v___x_1320_);
if (v___x_1322_ == 0)
{
lean_dec_ref(v_arg_1318_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
lean_dec_ref(v___x_1302_);
v___y_1280_ = v___x_1297_;
goto v___jp_1279_;
}
else
{
lean_object* v___x_1323_; size_t v___x_1324_; size_t v___x_1325_; uint8_t v___x_1326_; 
v___x_1323_ = l_Lean_Expr_constLevels_x21(v___x_1302_);
lean_dec_ref(v___x_1302_);
v___x_1324_ = lean_ptr_addr(v_arg_1315_);
v___x_1325_ = lean_ptr_addr(v_arg_1318_);
v___x_1326_ = lean_usize_dec_eq(v___x_1324_, v___x_1325_);
if (v___x_1326_ == 0)
{
lean_object* v___y_1327_; uint8_t v___y_1328_; 
lean_inc_ref(v_arg_1316_);
lean_inc_ref(v_arg_1314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1314_, v_arg_1316_, v___x_1321_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v___x_1297_, v_a_1249_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
if (v___y_1328_ == 0)
{
lean_object* v___y_1329_; uint8_t v___y_1330_; 
lean_inc_ref(v_arg_1317_);
lean_inc_ref(v_arg_1313_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1313_, v_arg_1317_, v___x_1321_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v___x_1297_, v_a_1249_);
v___y_1329_ = _res.v0;
v___y_1330_ = _res.v1;
}
lean_dec_ref_known(v___x_1297_, 3);
if (v___y_1330_ == 0)
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; uint8_t v_tag_1334_; 
v___x_1331_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__6));
v___x_1332_ = l_Lean_mkConst(v___x_1331_, v___x_1323_);
v___x_1333_ = l_Lean_mkApp8(v___x_1332_, v_arg_1315_, v_arg_1318_, v_arg_1314_, v_arg_1313_, v_arg_1317_, v_arg_1316_, v___y_1327_, v___y_1329_);
v_tag_1334_ = 0;
struct lean_results_1 _res = {v___x_1333_, v_tag_1334_};
return _res;
}
else
{
lean_dec(v___y_1327_);
lean_dec(v___x_1323_);
lean_dec_ref(v_arg_1318_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
struct lean_results_1 _res = {v___y_1329_, v___y_1330_};
return _res;
}
}
else
{
lean_dec(v___x_1323_);
lean_dec_ref(v_arg_1318_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
lean_dec_ref_known(v___x_1297_, 3);
struct lean_results_1 _res = {v___y_1327_, v___y_1328_};
return _res;
}
}
else
{
uint8_t v___x_1335_; lean_object* v___y_1336_; uint8_t v___y_1337_; 
lean_dec_ref(v_arg_1318_);
v___x_1335_ = 0;
lean_inc_ref(v_arg_1316_);
lean_inc_ref(v_arg_1314_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1314_, v_arg_1316_, v___x_1335_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v___x_1297_, v_a_1249_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v___y_1338_; uint8_t v___y_1339_; 
lean_inc_ref(v_arg_1317_);
lean_inc_ref(v_arg_1313_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1313_, v_arg_1317_, v___x_1335_, v_a_1240_, v_a_1241_, v_a_1242_, v_a_1243_, v_a_1244_, v_a_1245_, v_a_1246_, v_a_1247_, v___x_1297_, v_a_1249_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
lean_dec_ref_known(v___x_1297_, 3);
if (v___y_1339_ == 0)
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; uint8_t v_tag_1343_; 
v___x_1340_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrSymmProof___closed__8));
v___x_1341_ = l_Lean_mkConst(v___x_1340_, v___x_1323_);
v___x_1342_ = l_Lean_mkApp7(v___x_1341_, v_arg_1315_, v_arg_1314_, v_arg_1313_, v_arg_1317_, v_arg_1316_, v___y_1336_, v___y_1338_);
v_tag_1343_ = 0;
struct lean_results_1 _res = {v___x_1342_, v_tag_1343_};
return _res;
}
else
{
lean_dec(v___y_1336_);
lean_dec(v___x_1323_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
struct lean_results_1 _res = {v___y_1338_, v___y_1339_};
return _res;
}
}
else
{
lean_dec(v___x_1323_);
lean_dec_ref(v_arg_1317_);
lean_dec_ref(v_arg_1316_);
lean_dec_ref(v_arg_1315_);
lean_dec_ref(v_arg_1314_);
lean_dec_ref(v_arg_1313_);
lean_dec_ref_known(v___x_1297_, 3);
struct lean_results_1 _res = {v___y_1336_, v___y_1337_};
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
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3(void){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1353_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1354_ = lean_unsigned_to_nat(38u);
v___x_1355_ = lean_unsigned_to_nat(251u);
v___x_1356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__2));
v___x_1357_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1358_ = l_mkPanicMessageWithDecl(v___x_1357_, v___x_1356_, v___x_1355_, v___x_1354_, v___x_1353_);
return v___x_1358_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5(void){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1360_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__4));
v___x_1361_ = lean_unsigned_to_nat(6u);
v___x_1362_ = lean_unsigned_to_nat(261u);
v___x_1363_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__2));
v___x_1364_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1365_ = l_mkPanicMessageWithDecl(v___x_1364_, v___x_1363_, v___x_1362_, v___x_1361_, v___x_1360_);
return v___x_1365_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1368_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__1));
v___x_1369_ = lean_unsigned_to_nat(4u);
v___x_1370_ = lean_unsigned_to_nat(219u);
v___x_1371_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__0));
v___x_1372_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1373_ = l_mkPanicMessageWithDecl(v___x_1372_, v___x_1371_, v___x_1370_, v___x_1369_, v___x_1368_);
return v___x_1373_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof(lean_object* v_lhs_1374_, lean_object* v_rhs_1375_, uint8_t v_heq_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_){
_start:
{
lean_object* v_numArgs_1388_; lean_object* v___x_1389_; uint8_t v___x_1390_; 
v_numArgs_1388_ = l_Lean_Expr_getAppNumArgs(v_lhs_1374_);
v___x_1389_ = l_Lean_Expr_getAppNumArgs(v_rhs_1375_);
v___x_1390_ = lean_nat_dec_eq(v___x_1389_, v_numArgs_1388_);
lean_dec(v___x_1389_);
if (v___x_1390_ == 0)
{
lean_object* v___x_1391_; 
lean_dec(v_numArgs_1388_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
v___x_1391_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1391_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
}
else
{
lean_object* v_f_1394_; lean_object* v_g_1395_; lean_object* v___x_1396_; lean_object* v___y_1397_; uint8_t v___y_1398_; 
v_f_1394_ = l_Lean_Expr_getAppFn(v_lhs_1374_);
v_g_1395_ = l_Lean_Expr_getAppFn(v_rhs_1375_);
v___x_1396_ = lean_box(0);
lean_inc_ref(v_f_1394_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_1394_, v___x_1396_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v___y_1397_ = _res.v0;
v___y_1398_ = _res.v1;
}
if (v___y_1398_ == 0)
{
lean_object* v___x_1399_; uint8_t v___x_1400_; 
v___x_1399_ = l_Lean_Meta_FunInfo_getArity(v___y_1397_);
lean_dec(v___y_1397_);
v___x_1400_ = lean_nat_dec_lt(v___x_1399_, v_numArgs_1388_);
lean_dec(v___x_1399_);
if (v___x_1400_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(v_f_1394_, v_g_1395_, v_numArgs_1388_, v_lhs_1374_, v_rhs_1375_, v_heq_1376_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
}
else
{
lean_object* v___x_1403_; 
lean_dec_ref(v_g_1395_);
lean_dec_ref(v_f_1394_);
lean_dec(v_numArgs_1388_);
lean_inc_ref(v_lhs_1374_);
v___x_1403_ = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommonPrefix(v_lhs_1374_, v_rhs_1375_);
if (lean_obj_tag(v___x_1403_) == 1)
{
lean_object* v_val_1404_; lean_object* v_fst_1405_; lean_object* v_snd_1406_; lean_object* v_a_1408_; lean_object* v___y_1413_; uint8_t v___y_1414_; 
v_val_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_val_1404_);
lean_dec_ref_known(v___x_1403_, 1);
v_fst_1405_ = lean_ctor_get(v_val_1404_, 0);
lean_inc(v_fst_1405_);
v_snd_1406_ = lean_ctor_get(v_val_1404_, 1);
lean_inc_n(v_snd_1406_, 2);
lean_dec(v_val_1404_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkHCongrWithArity___redArg(v_fst_1405_, v_snd_1406_, v_a_1380_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
v_a_1408_ = v___y_1413_;
goto v___jp_1407_;
}
else
{
uint8_t v___x_1415_; 
v___x_1415_ = l_Lean_Exception_isInterrupt(v___y_1413_);
if (v___x_1415_ == 0)
{
uint8_t v___x_1416_; 
lean_inc(v___y_1413_);
v___x_1416_ = l_Lean_Exception_isRuntime(v___y_1413_);
if (v___x_1416_ == 0)
{
lean_object* v___y_1417_; uint8_t v___y_1418_; 
lean_dec(v___y_1413_);
lean_inc_ref(v_rhs_1375_);
lean_inc_ref(v_lhs_1374_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0(v_lhs_1374_, v_rhs_1375_, lean_box(0), v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v___y_1417_ = _res.v0;
v___y_1418_ = _res.v1;
}
if (v___y_1418_ == 0)
{
v_a_1408_ = v___y_1417_;
goto v___jp_1407_;
}
else
{
uint8_t v_tag_1419_; 
lean_dec(v_snd_1406_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
v_tag_1419_ = 1;
struct lean_results_1 _res = {v___y_1417_, v_tag_1419_};
return _res;
}
}
else
{
uint8_t v_tag_1420_; 
lean_dec(v_snd_1406_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
v_tag_1420_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1420_};
return _res;
}
}
else
{
uint8_t v_tag_1421_; 
lean_dec(v_snd_1406_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
v_tag_1421_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1421_};
return _res;
}
}
v___jp_1407_:
{
lean_object* v___y_1409_; uint8_t v___y_1410_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(v_a_1408_, v_lhs_1374_, v_rhs_1375_, v_snd_1406_, v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
lean_dec(v_snd_1406_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
lean_dec_ref(v_a_1408_);
if (v___y_1410_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v___y_1409_, v_heq_1376_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
}
else
{
struct lean_results_1 _res = {v___y_1409_, v___y_1410_};
return _res;
}
}
}
else
{
lean_dec(v___x_1403_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___lam__0(v_lhs_1374_, v_rhs_1375_, lean_box(0), v_a_1377_, v_a_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_);
}
}
}
else
{
uint8_t v_tag_1424_; 
lean_dec_ref(v_g_1395_);
lean_dec_ref(v_f_1394_);
lean_dec(v_numArgs_1388_);
lean_dec_ref(v_rhs_1375_);
lean_dec_ref(v_lhs_1374_);
v_tag_1424_ = 1;
struct lean_results_1 _res = {v___y_1397_, v_tag_1424_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop(lean_object* v_lhs_1425_, lean_object* v_rhs_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_){
_start:
{
uint8_t v___x_1438_; 
v___x_1438_ = l_Lean_Expr_isApp(v_lhs_1425_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; uint8_t v_tag_1440_; 
v___x_1439_ = lean_box(0);
v_tag_1440_ = 0;
struct lean_results_1 _res = {v___x_1439_, v_tag_1440_};
return _res;
}
else
{
lean_object* v_a_u2081_1441_; lean_object* v_a_u2082_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___y_1445_; uint8_t v___y_1446_; 
v_a_u2081_1441_ = l_Lean_Expr_appArg_x21(v_lhs_1425_);
v_a_u2082_1442_ = l_Lean_Expr_appArg_x21(v_rhs_1426_);
v___x_1443_ = l_Lean_Expr_appFn_x21(v_lhs_1425_);
v___x_1444_ = l_Lean_Expr_appFn_x21(v_rhs_1426_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop(v___x_1443_, v___x_1444_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
lean_dec_ref(v___x_1444_);
if (v___y_1446_ == 0)
{
if (lean_obj_tag(v___y_1445_) == 1)
{
lean_object* v_val_1447_; lean_object* v___x_1449_; uint8_t v_isShared_1450_; uint8_t v_isSharedCheck_1471_; 
lean_dec_ref(v___x_1443_);
v_val_1447_ = lean_ctor_get(v___y_1445_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v___y_1445_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1449_ = v___y_1445_;
v_isShared_1450_ = v_isSharedCheck_1471_;
goto v_resetjp_1448_;
}
else
{
lean_inc(v_val_1447_);
lean_dec(v___y_1445_);
v___x_1449_ = lean_box(0);
v_isShared_1450_ = v_isSharedCheck_1471_;
goto v_resetjp_1448_;
}
v_resetjp_1448_:
{
size_t v___x_1451_; size_t v___x_1452_; uint8_t v___x_1453_; 
v___x_1451_ = lean_ptr_addr(v_a_u2081_1441_);
v___x_1452_ = lean_ptr_addr(v_a_u2082_1442_);
v___x_1453_ = lean_usize_dec_eq(v___x_1451_, v___x_1452_);
if (v___x_1453_ == 0)
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_a_u2081_1441_, v_a_u2082_1442_, v___x_1453_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___y_1456_; uint8_t v___y_1457_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongr(v_val_1447_, v___y_1454_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
lean_object* v___x_1459_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 0, v___y_1456_);
v___x_1459_ = v___x_1449_;
goto v_reusejp_1458_;
}
else
{
lean_object* v_reuseFailAlloc_1461_; 
v_reuseFailAlloc_1461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1461_, 0, v___y_1456_);
v___x_1459_ = v_reuseFailAlloc_1461_;
goto v_reusejp_1458_;
}
v_reusejp_1458_:
{
uint8_t v_tag_1460_; 
v_tag_1460_ = 0;
struct lean_results_1 _res = {v___x_1459_, v_tag_1460_};
return _res;
}
}
else
{
uint8_t v_tag_1462_; 
lean_del_object(v___x_1449_);
v_tag_1462_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1462_};
return _res;
}
}
else
{
uint8_t v_tag_1463_; 
lean_del_object(v___x_1449_);
lean_dec(v_val_1447_);
v_tag_1463_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1463_};
return _res;
}
}
else
{
lean_object* v___y_1464_; uint8_t v___y_1465_; 
lean_dec_ref(v_a_u2082_1442_);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_val_1447_, v_a_u2081_1441_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1464_ = _res.v0;
v___y_1465_ = _res.v1;
}
if (v___y_1465_ == 0)
{
lean_object* v___x_1467_; 
if (v_isShared_1450_ == 0)
{
lean_ctor_set(v___x_1449_, 0, v___y_1464_);
v___x_1467_ = v___x_1449_;
goto v_reusejp_1466_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___y_1464_);
v___x_1467_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1466_;
}
v_reusejp_1466_:
{
uint8_t v_tag_1468_; 
v_tag_1468_ = 0;
struct lean_results_1 _res = {v___x_1467_, v_tag_1468_};
return _res;
}
}
else
{
uint8_t v_tag_1470_; 
lean_del_object(v___x_1449_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1464_, v_tag_1470_};
return _res;
}
}
}
}
else
{
size_t v___x_1472_; size_t v___x_1473_; uint8_t v___x_1474_; 
lean_dec(v___y_1445_);
v___x_1472_ = lean_ptr_addr(v_a_u2081_1441_);
v___x_1473_ = lean_ptr_addr(v_a_u2082_1442_);
v___x_1474_ = lean_usize_dec_eq(v___x_1472_, v___x_1473_);
if (v___x_1474_ == 0)
{
lean_object* v___y_1475_; uint8_t v___y_1476_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_a_u2081_1441_, v_a_u2082_1442_, v___x_1474_, v_a_1427_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1475_ = _res.v0;
v___y_1476_ = _res.v1;
}
if (v___y_1476_ == 0)
{
lean_object* v___y_1477_; uint8_t v___y_1478_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrArg(v___x_1443_, v___y_1475_, v_a_1433_, v_a_1434_, v_a_1435_, v_a_1436_);
v___y_1477_ = _res.v0;
v___y_1478_ = _res.v1;
}
if (v___y_1478_ == 0)
{
lean_object* v___x_1479_; uint8_t v_tag_1480_; 
v___x_1479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1479_, 0, v___y_1477_);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v___x_1479_, v_tag_1480_};
return _res;
}
else
{
uint8_t v_tag_1481_; 
v_tag_1481_ = 1;
struct lean_results_1 _res = {v___y_1477_, v_tag_1481_};
return _res;
}
}
else
{
uint8_t v_tag_1482_; 
lean_dec_ref(v___x_1443_);
v_tag_1482_ = 1;
struct lean_results_1 _res = {v___y_1475_, v_tag_1482_};
return _res;
}
}
else
{
lean_object* v___x_1483_; uint8_t v_tag_1484_; 
lean_dec_ref(v___x_1443_);
lean_dec_ref(v_a_u2082_1442_);
lean_dec_ref(v_a_u2081_1441_);
v___x_1483_ = lean_box(0);
v_tag_1484_ = 0;
struct lean_results_1 _res = {v___x_1483_, v_tag_1484_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_1443_);
lean_dec_ref(v_a_u2082_1442_);
lean_dec_ref(v_a_u2081_1441_);
struct lean_results_1 _res = {v___y_1445_, v___y_1446_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3(void){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1488_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__2));
v___x_1489_ = lean_unsigned_to_nat(14u);
v___x_1490_ = lean_unsigned_to_nat(22u);
v___x_1491_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__1));
v___x_1492_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__0));
v___x_1493_ = l_mkPanicMessageWithDecl(v___x_1492_, v___x_1491_, v___x_1490_, v___x_1489_, v___x_1488_);
return v___x_1493_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof(lean_object* v_lhs_1494_, lean_object* v_rhs_1495_, uint8_t v_heq_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_){
_start:
{
lean_object* v___y_1508_; uint8_t v___y_1509_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop(v_lhs_1494_, v_rhs_1495_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
if (v___y_1509_ == 0)
{
lean_object* v___y_1511_; 
if (!lean_is_scalar(v___y_1508_))
{
lean_object* v_val_1517_; 
v_val_1517_ = lean_ctor_get(v___y_1508_, 0);
lean_inc(v_val_1517_);
lean_dec_ref_known(v___y_1508_, 1);
v___y_1511_ = v_val_1517_;
goto v___jp_1510_;
}
else
{
lean_object* v___x_1515_; lean_object* v___x_1516_; 
v___x_1515_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___closed__3);
v___x_1516_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_spec__14(v___x_1515_);
v___y_1511_ = v___x_1516_;
goto v___jp_1510_;
}
v___jp_1510_:
{
if (v_heq_1496_ == 0)
{
uint8_t v_tag_1512_; 
v_tag_1512_ = 0;
struct lean_results_1 _res = {v___y_1511_, v_tag_1512_};
return _res;
}
else
{
return l_Lean_Meta_mkHEqOfEq(v___y_1511_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_);
}
}
}
else
{
uint8_t v_tag_1518_; 
v_tag_1518_ = 1;
struct lean_results_1 _res = {v___y_1508_, v_tag_1518_};
return _res;
}
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__1(void){
_start:
{
lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; 
v___x_1520_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1521_ = lean_unsigned_to_nat(36u);
v___x_1522_ = lean_unsigned_to_nat(143u);
v___x_1523_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__0));
v___x_1524_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1525_ = l_mkPanicMessageWithDecl(v___x_1524_, v___x_1523_, v___x_1522_, v___x_1521_, v___x_1520_);
return v___x_1525_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__2(void){
_start:
{
lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; 
v___x_1526_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1527_ = lean_unsigned_to_nat(34u);
v___x_1528_ = lean_unsigned_to_nat(144u);
v___x_1529_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__0));
v___x_1530_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1531_ = l_mkPanicMessageWithDecl(v___x_1530_, v___x_1529_, v___x_1528_, v___x_1527_, v___x_1526_);
return v___x_1531_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__4(void){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1533_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__3));
v___x_1534_ = lean_unsigned_to_nat(4u);
v___x_1535_ = lean_unsigned_to_nat(145u);
v___x_1536_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__0));
v___x_1537_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1538_ = l_mkPanicMessageWithDecl(v___x_1537_, v___x_1536_, v___x_1535_, v___x_1534_, v___x_1533_);
return v___x_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkEqCongrProof(lean_object* v_lhs_1549_, lean_object* v_rhs_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_){
_start:
{
lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v___y_1565_; lean_object* v___y_1566_; lean_object* v___y_1567_; lean_object* v___y_1568_; lean_object* v___y_1569_; lean_object* v___y_1570_; lean_object* v___y_1571_; lean_object* v___y_1572_; lean_object* v___y_1577_; lean_object* v___y_1578_; lean_object* v___y_1579_; lean_object* v___y_1580_; lean_object* v___y_1581_; lean_object* v___y_1582_; lean_object* v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1591_; lean_object* v_toCold_1595_; lean_object* v_currRecDepth_1596_; lean_object* v_ref_1597_; uint16_t v_optionFlags_1598_; uint8_t v_suppressElabErrors_1599_; uint8_t v_checkDeprecated_1600_; uint8_t v_isRecordingDeps_1601_; lean_object* v_maxRecDepth_1602_; lean_object* v___x_1603_; uint8_t v___x_1604_; lean_object* v___x_1655_; uint8_t v___x_1656_; 
v_toCold_1595_ = lean_ctor_get(v_a_1559_, 0);
v_currRecDepth_1596_ = lean_ctor_get(v_a_1559_, 1);
v_ref_1597_ = lean_ctor_get(v_a_1559_, 2);
v_optionFlags_1598_ = lean_ctor_get_uint16(v_a_1559_, sizeof(void*)*3);
v_suppressElabErrors_1599_ = lean_ctor_get_uint8(v_a_1559_, sizeof(void*)*3 + 2);
v_checkDeprecated_1600_ = lean_ctor_get_uint8(v_a_1559_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1601_ = lean_ctor_get_uint8(v_a_1559_, sizeof(void*)*3 + 4);
v_maxRecDepth_1602_ = lean_ctor_get(v_toCold_1595_, 3);
v___x_1603_ = l_Lean_Expr_cleanupAnnotations(v_lhs_1549_);
v___x_1604_ = l_Lean_Expr_isApp(v___x_1603_);
v___x_1655_ = lean_unsigned_to_nat(0u);
v___x_1656_ = lean_nat_dec_eq(v_maxRecDepth_1602_, v___x_1655_);
if (v___x_1656_ == 0)
{
uint8_t v___x_1657_; 
v___x_1657_ = lean_nat_dec_eq(v_currRecDepth_1596_, v_maxRecDepth_1602_);
if (v___x_1657_ == 0)
{
goto v___jp_1605_;
}
else
{
lean_dec_ref(v___x_1603_);
lean_inc(v_ref_1597_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(v_ref_1597_);
}
}
else
{
goto v___jp_1605_;
}
v___jp_1562_:
{
lean_object* v___x_1573_; lean_object* v___y_1574_; uint8_t v___y_1575_; 
v___x_1573_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrProof___closed__1, &l_Lean_Meta_Grind_mkEqCongrProof___closed__1_once, _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__1);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1573_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
lean_dec_ref(v___y_1571_);
struct lean_results_1 _res = {v___y_1574_, v___y_1575_};
return _res;
}
v___jp_1576_:
{
lean_object* v___x_1587_; lean_object* v___y_1588_; uint8_t v___y_1589_; 
v___x_1587_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrProof___closed__2, &l_Lean_Meta_Grind_mkEqCongrProof___closed__2_once, _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__2);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1587_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
v___y_1588_ = _res.v0;
v___y_1589_ = _res.v1;
}
lean_dec_ref(v___y_1585_);
struct lean_results_1 _res = {v___y_1588_, v___y_1589_};
return _res;
}
v___jp_1590_:
{
lean_object* v___x_1592_; lean_object* v___y_1593_; uint8_t v___y_1594_; 
v___x_1592_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqCongrProof___closed__4, &l_Lean_Meta_Grind_mkEqCongrProof___closed__4_once, _init_l_Lean_Meta_Grind_mkEqCongrProof___closed__4);
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1592_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v___y_1591_, v_a_1560_);
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
lean_dec_ref(v___y_1591_);
struct lean_results_1 _res = {v___y_1593_, v___y_1594_};
return _res;
}
v___jp_1605_:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = lean_unsigned_to_nat(1u);
v___x_1607_ = lean_nat_add(v_currRecDepth_1596_, v___x_1606_);
lean_inc(v_ref_1597_);
lean_inc_ref(v_toCold_1595_);
v___x_1608_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1608_, 0, v_toCold_1595_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
lean_ctor_set(v___x_1608_, 2, v_ref_1597_);
lean_ctor_set_uint16(v___x_1608_, sizeof(void*)*3, v_optionFlags_1598_);
lean_ctor_set_uint8(v___x_1608_, sizeof(void*)*3 + 2, v_suppressElabErrors_1599_);
lean_ctor_set_uint8(v___x_1608_, sizeof(void*)*3 + 3, v_checkDeprecated_1600_);
lean_ctor_set_uint8(v___x_1608_, sizeof(void*)*3 + 4, v_isRecordingDeps_1601_);
if (v___x_1604_ == 0)
{
lean_dec_ref(v___x_1603_);
v___y_1563_ = v_a_1551_;
v___y_1564_ = v_a_1552_;
v___y_1565_ = v_a_1553_;
v___y_1566_ = v_a_1554_;
v___y_1567_ = v_a_1555_;
v___y_1568_ = v_a_1556_;
v___y_1569_ = v_a_1557_;
v___y_1570_ = v_a_1558_;
v___y_1571_ = v___x_1608_;
v___y_1572_ = v_a_1560_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1609_; uint8_t v___x_1610_; 
v___x_1609_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1603_);
v___x_1610_ = l_Lean_Expr_isApp(v___x_1609_);
if (v___x_1610_ == 0)
{
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1563_ = v_a_1551_;
v___y_1564_ = v_a_1552_;
v___y_1565_ = v_a_1553_;
v___y_1566_ = v_a_1554_;
v___y_1567_ = v_a_1555_;
v___y_1568_ = v_a_1556_;
v___y_1569_ = v_a_1557_;
v___y_1570_ = v_a_1558_;
v___y_1571_ = v___x_1608_;
v___y_1572_ = v_a_1560_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1611_; uint8_t v___x_1612_; 
v___x_1611_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1609_);
v___x_1612_ = l_Lean_Expr_isApp(v___x_1611_);
if (v___x_1612_ == 0)
{
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1563_ = v_a_1551_;
v___y_1564_ = v_a_1552_;
v___y_1565_ = v_a_1553_;
v___y_1566_ = v_a_1554_;
v___y_1567_ = v_a_1555_;
v___y_1568_ = v_a_1556_;
v___y_1569_ = v_a_1557_;
v___y_1570_ = v_a_1558_;
v___y_1571_ = v___x_1608_;
v___y_1572_ = v_a_1560_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1613_; lean_object* v___x_1614_; uint8_t v___x_1615_; 
v___x_1613_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1611_);
v___x_1614_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1));
v___x_1615_ = l_Lean_Expr_isConstOf(v___x_1613_, v___x_1614_);
if (v___x_1615_ == 0)
{
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1563_ = v_a_1551_;
v___y_1564_ = v_a_1552_;
v___y_1565_ = v_a_1553_;
v___y_1566_ = v_a_1554_;
v___y_1567_ = v_a_1555_;
v___y_1568_ = v_a_1556_;
v___y_1569_ = v_a_1557_;
v___y_1570_ = v_a_1558_;
v___y_1571_ = v___x_1608_;
v___y_1572_ = v_a_1560_;
goto v___jp_1562_;
}
else
{
lean_object* v___x_1616_; uint8_t v___x_1617_; 
v___x_1616_ = l_Lean_Expr_cleanupAnnotations(v_rhs_1550_);
v___x_1617_ = l_Lean_Expr_isApp(v___x_1616_);
if (v___x_1617_ == 0)
{
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1577_ = v_a_1551_;
v___y_1578_ = v_a_1552_;
v___y_1579_ = v_a_1553_;
v___y_1580_ = v_a_1554_;
v___y_1581_ = v_a_1555_;
v___y_1582_ = v_a_1556_;
v___y_1583_ = v_a_1557_;
v___y_1584_ = v_a_1558_;
v___y_1585_ = v___x_1608_;
v___y_1586_ = v_a_1560_;
goto v___jp_1576_;
}
else
{
lean_object* v___x_1618_; uint8_t v___x_1619_; 
v___x_1618_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1616_);
v___x_1619_ = l_Lean_Expr_isApp(v___x_1618_);
if (v___x_1619_ == 0)
{
lean_dec_ref(v___x_1618_);
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1577_ = v_a_1551_;
v___y_1578_ = v_a_1552_;
v___y_1579_ = v_a_1553_;
v___y_1580_ = v_a_1554_;
v___y_1581_ = v_a_1555_;
v___y_1582_ = v_a_1556_;
v___y_1583_ = v_a_1557_;
v___y_1584_ = v_a_1558_;
v___y_1585_ = v___x_1608_;
v___y_1586_ = v_a_1560_;
goto v___jp_1576_;
}
else
{
lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1620_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1618_);
v___x_1621_ = l_Lean_Expr_isApp(v___x_1620_);
if (v___x_1621_ == 0)
{
lean_dec_ref(v___x_1620_);
lean_dec_ref(v___x_1618_);
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1577_ = v_a_1551_;
v___y_1578_ = v_a_1552_;
v___y_1579_ = v_a_1553_;
v___y_1580_ = v_a_1554_;
v___y_1581_ = v_a_1555_;
v___y_1582_ = v_a_1556_;
v___y_1583_ = v_a_1557_;
v___y_1584_ = v_a_1558_;
v___y_1585_ = v___x_1608_;
v___y_1586_ = v_a_1560_;
goto v___jp_1576_;
}
else
{
lean_object* v___x_1622_; uint8_t v___x_1623_; 
v___x_1622_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1620_);
v___x_1623_ = l_Lean_Expr_isConstOf(v___x_1622_, v___x_1614_);
lean_dec_ref(v___x_1622_);
if (v___x_1623_ == 0)
{
lean_dec_ref(v___x_1620_);
lean_dec_ref(v___x_1618_);
lean_dec_ref(v___x_1616_);
lean_dec_ref(v___x_1613_);
lean_dec_ref(v___x_1611_);
lean_dec_ref(v___x_1609_);
lean_dec_ref(v___x_1603_);
v___y_1577_ = v_a_1551_;
v___y_1578_ = v_a_1552_;
v___y_1579_ = v_a_1553_;
v___y_1580_ = v_a_1554_;
v___y_1581_ = v_a_1555_;
v___y_1582_ = v_a_1556_;
v___y_1583_ = v_a_1557_;
v___y_1584_ = v_a_1558_;
v___y_1585_ = v___x_1608_;
v___y_1586_ = v_a_1560_;
goto v___jp_1576_;
}
else
{
lean_object* v_arg_1624_; lean_object* v_arg_1625_; lean_object* v_arg_1626_; lean_object* v_arg_1627_; lean_object* v_arg_1628_; lean_object* v_arg_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; 
v_arg_1624_ = lean_ctor_get(v___x_1603_, 1);
lean_inc_ref(v_arg_1624_);
lean_dec_ref(v___x_1603_);
v_arg_1625_ = lean_ctor_get(v___x_1609_, 1);
lean_inc_ref(v_arg_1625_);
lean_dec_ref(v___x_1609_);
v_arg_1626_ = lean_ctor_get(v___x_1611_, 1);
lean_inc_ref(v_arg_1626_);
lean_dec_ref(v___x_1611_);
v_arg_1627_ = lean_ctor_get(v___x_1616_, 1);
lean_inc_ref(v_arg_1627_);
lean_dec_ref(v___x_1616_);
v_arg_1628_ = lean_ctor_get(v___x_1618_, 1);
lean_inc_ref(v_arg_1628_);
lean_dec_ref(v___x_1618_);
v_arg_1629_ = lean_ctor_get(v___x_1620_, 1);
lean_inc_ref(v_arg_1629_);
lean_dec_ref(v___x_1620_);
v___x_1630_ = lean_st_ref_get(v_a_1551_);
v___x_1631_ = lean_st_ref_get(v_a_1551_);
v___x_1632_ = l_Lean_Meta_Grind_Goal_hasSameRoot(v___x_1630_, v_arg_1625_, v_arg_1628_);
lean_dec(v___x_1630_);
if (v___x_1632_ == 0)
{
lean_dec(v___x_1631_);
lean_dec_ref(v_arg_1629_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
lean_dec_ref(v___x_1613_);
v___y_1591_ = v___x_1608_;
goto v___jp_1590_;
}
else
{
uint8_t v___x_1633_; 
v___x_1633_ = l_Lean_Meta_Grind_Goal_hasSameRoot(v___x_1631_, v_arg_1624_, v_arg_1627_);
lean_dec(v___x_1631_);
if (v___x_1633_ == 0)
{
lean_dec_ref(v_arg_1629_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
lean_dec_ref(v___x_1613_);
v___y_1591_ = v___x_1608_;
goto v___jp_1590_;
}
else
{
lean_object* v___x_1634_; size_t v___x_1635_; size_t v___x_1636_; uint8_t v___x_1637_; 
v___x_1634_ = l_Lean_Expr_constLevels_x21(v___x_1613_);
lean_dec_ref(v___x_1613_);
v___x_1635_ = lean_ptr_addr(v_arg_1626_);
v___x_1636_ = lean_ptr_addr(v_arg_1629_);
v___x_1637_ = lean_usize_dec_eq(v___x_1635_, v___x_1636_);
if (v___x_1637_ == 0)
{
lean_object* v___y_1638_; uint8_t v___y_1639_; 
lean_inc_ref(v_arg_1628_);
lean_inc_ref(v_arg_1625_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1625_, v_arg_1628_, v___x_1632_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v___x_1608_, v_a_1560_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
if (v___y_1639_ == 0)
{
lean_object* v___y_1640_; uint8_t v___y_1641_; 
lean_inc_ref(v_arg_1627_);
lean_inc_ref(v_arg_1624_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1624_, v_arg_1627_, v___x_1632_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v___x_1608_, v_a_1560_);
v___y_1640_ = _res.v0;
v___y_1641_ = _res.v1;
}
lean_dec_ref_known(v___x_1608_, 3);
if (v___y_1641_ == 0)
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; uint8_t v_tag_1645_; 
v___x_1642_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__6));
v___x_1643_ = l_Lean_mkConst(v___x_1642_, v___x_1634_);
v___x_1644_ = l_Lean_mkApp8(v___x_1643_, v_arg_1626_, v_arg_1629_, v_arg_1625_, v_arg_1624_, v_arg_1628_, v_arg_1627_, v___y_1638_, v___y_1640_);
v_tag_1645_ = 0;
struct lean_results_1 _res = {v___x_1644_, v_tag_1645_};
return _res;
}
else
{
lean_dec(v___y_1638_);
lean_dec(v___x_1634_);
lean_dec_ref(v_arg_1629_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
struct lean_results_1 _res = {v___y_1640_, v___y_1641_};
return _res;
}
}
else
{
lean_dec(v___x_1634_);
lean_dec_ref(v_arg_1629_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
lean_dec_ref_known(v___x_1608_, 3);
struct lean_results_1 _res = {v___y_1638_, v___y_1639_};
return _res;
}
}
else
{
uint8_t v___x_1646_; lean_object* v___y_1647_; uint8_t v___y_1648_; 
lean_dec_ref(v_arg_1629_);
v___x_1646_ = 0;
lean_inc_ref(v_arg_1628_);
lean_inc_ref(v_arg_1625_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1625_, v_arg_1628_, v___x_1646_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v___x_1608_, v_a_1560_);
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
if (v___y_1648_ == 0)
{
lean_object* v___y_1649_; uint8_t v___y_1650_; 
lean_inc_ref(v_arg_1627_);
lean_inc_ref(v_arg_1624_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_arg_1624_, v_arg_1627_, v___x_1646_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v___x_1608_, v_a_1560_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
lean_dec_ref_known(v___x_1608_, 3);
if (v___y_1650_ == 0)
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; uint8_t v_tag_1654_; 
v___x_1651_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqCongrProof___closed__8));
v___x_1652_ = l_Lean_mkConst(v___x_1651_, v___x_1634_);
v___x_1653_ = l_Lean_mkApp7(v___x_1652_, v_arg_1626_, v_arg_1625_, v_arg_1624_, v_arg_1628_, v_arg_1627_, v___y_1647_, v___y_1649_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
else
{
lean_dec(v___y_1647_);
lean_dec(v___x_1634_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
struct lean_results_1 _res = {v___y_1649_, v___y_1650_};
return _res;
}
}
else
{
lean_dec(v___x_1634_);
lean_dec_ref(v_arg_1628_);
lean_dec_ref(v_arg_1627_);
lean_dec_ref(v_arg_1626_);
lean_dec_ref(v_arg_1625_);
lean_dec_ref(v_arg_1624_);
lean_dec_ref_known(v___x_1608_, 3);
struct lean_results_1 _res = {v___y_1647_, v___y_1648_};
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
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4(void){
_start:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; 
v___x_1670_ = lean_box(0);
v___x_1671_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__3));
v___x_1672_ = l_Lean_mkConst(v___x_1671_, v___x_1670_);
return v___x_1672_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr(lean_object* v_lhs_1673_, lean_object* v_rhs_1674_, uint8_t v_heq_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v___x_1687_; lean_object* v_p_1688_; lean_object* v_hp_1689_; lean_object* v___x_1690_; lean_object* v_q_1691_; lean_object* v_hq_1692_; uint8_t v___x_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v___x_1687_ = l_Lean_Expr_appFn_x21(v_lhs_1673_);
v_p_1688_ = l_Lean_Expr_appArg_x21(v___x_1687_);
lean_dec_ref(v___x_1687_);
v_hp_1689_ = l_Lean_Expr_appArg_x21(v_lhs_1673_);
v___x_1690_ = l_Lean_Expr_appFn_x21(v_rhs_1674_);
v_q_1691_ = l_Lean_Expr_appArg_x21(v___x_1690_);
lean_dec_ref(v___x_1690_);
v_hq_1692_ = l_Lean_Expr_appArg_x21(v_rhs_1674_);
v___x_1693_ = 0;
lean_inc_ref(v_q_1691_);
lean_inc_ref(v_p_1688_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_p_1688_, v_q_1691_, v___x_1693_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
if (v___y_1695_ == 0)
{
lean_object* v___x_1696_; lean_object* v___x_1697_; 
v___x_1696_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___closed__4);
v___x_1697_ = l_Lean_mkApp5(v___x_1696_, v_p_1688_, v_q_1691_, v___y_1694_, v_hp_1689_, v_hq_1692_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v___x_1697_, v_heq_1675_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_);
}
else
{
lean_dec_ref(v_hq_1692_);
lean_dec_ref(v_q_1691_);
lean_dec_ref(v_hp_1689_);
lean_dec_ref(v_p_1688_);
struct lean_results_1 _res = {v___y_1694_, v___y_1695_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2(void){
_start:
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; 
v___x_1710_ = lean_box(0);
v___x_1711_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__1));
v___x_1712_ = l_Lean_mkConst(v___x_1711_, v___x_1710_);
return v___x_1712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr(lean_object* v_lhs_1713_, lean_object* v_rhs_1714_, uint8_t v_heq_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v___x_1727_; lean_object* v_p_1728_; lean_object* v_hp_1729_; lean_object* v___x_1730_; lean_object* v_q_1731_; lean_object* v_hq_1732_; uint8_t v___x_1733_; lean_object* v___y_1734_; uint8_t v___y_1735_; 
v___x_1727_ = l_Lean_Expr_appFn_x21(v_lhs_1713_);
v_p_1728_ = l_Lean_Expr_appArg_x21(v___x_1727_);
lean_dec_ref(v___x_1727_);
v_hp_1729_ = l_Lean_Expr_appArg_x21(v_lhs_1713_);
v___x_1730_ = l_Lean_Expr_appFn_x21(v_rhs_1714_);
v_q_1731_ = l_Lean_Expr_appArg_x21(v___x_1730_);
lean_dec_ref(v___x_1730_);
v_hq_1732_ = l_Lean_Expr_appArg_x21(v_rhs_1714_);
v___x_1733_ = 0;
lean_inc_ref(v_q_1731_);
lean_inc_ref(v_p_1728_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_p_1728_, v_q_1731_, v___x_1733_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_);
v___y_1734_ = _res.v0;
v___y_1735_ = _res.v1;
}
if (v___y_1735_ == 0)
{
lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1736_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___closed__2);
v___x_1737_ = l_Lean_mkApp5(v___x_1736_, v_p_1728_, v_q_1731_, v___y_1734_, v_hp_1729_, v_hq_1732_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v___x_1737_, v_heq_1715_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_);
}
else
{
lean_dec_ref(v_hq_1732_);
lean_dec_ref(v_q_1731_);
lean_dec_ref(v_hp_1729_);
lean_dec_ref(v_p_1728_);
struct lean_results_1 _res = {v___y_1734_, v___y_1735_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof(lean_object* v_lhs_1740_, lean_object* v_rhs_1741_, uint8_t v_heq_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_){
_start:
{
if (lean_ptr_tag(v_lhs_1740_) == 7)
{
if (lean_ptr_tag(v_rhs_1741_) == 7)
{
lean_object* v_binderType_1754_; lean_object* v_body_1755_; lean_object* v_binderType_1756_; lean_object* v_body_1757_; lean_object* v___y_1759_; lean_object* v___y_1760_; lean_object* v___y_1777_; lean_object* v___x_1800_; uint8_t v_transparency_1801_; uint8_t v___x_1802_; uint8_t v___x_1803_; 
v_binderType_1754_ = lean_ctor_get(v_lhs_1740_, 1);
lean_inc_ref(v_binderType_1754_);
v_body_1755_ = lean_ctor_get(v_lhs_1740_, 2);
lean_inc_ref(v_body_1755_);
lean_dec_ref_known(v_lhs_1740_, 3);
v_binderType_1756_ = lean_ctor_get(v_rhs_1741_, 1);
lean_inc_ref(v_binderType_1756_);
v_body_1757_ = lean_ctor_get(v_rhs_1741_, 2);
lean_inc_ref(v_body_1757_);
lean_dec_ref_known(v_rhs_1741_, 3);
v___x_1800_ = l_Lean_Meta_Context_config(v_a_1749_);
v_transparency_1801_ = lean_ctor_get_uint8(v___x_1800_, 9);
lean_dec_ref(v___x_1800_);
v___x_1802_ = 1;
v___x_1803_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1801_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_object* v_keyedConfig_1804_; uint8_t v_trackZetaDelta_1805_; lean_object* v_zetaDeltaSet_1806_; lean_object* v_lctx_1807_; lean_object* v_localInstances_1808_; lean_object* v_defEqCtx_x3f_1809_; lean_object* v_synthPendingDepth_1810_; lean_object* v_customCanUnfoldPredicate_x3f_1811_; uint8_t v_univApprox_1812_; uint8_t v_inTypeClassResolution_1813_; uint8_t v_cacheInferType_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1817_; 
v_keyedConfig_1804_ = lean_ctor_get(v_a_1749_, 0);
v_trackZetaDelta_1805_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7);
v_zetaDeltaSet_1806_ = lean_ctor_get(v_a_1749_, 1);
v_lctx_1807_ = lean_ctor_get(v_a_1749_, 2);
v_localInstances_1808_ = lean_ctor_get(v_a_1749_, 3);
v_defEqCtx_x3f_1809_ = lean_ctor_get(v_a_1749_, 4);
v_synthPendingDepth_1810_ = lean_ctor_get(v_a_1749_, 5);
v_customCanUnfoldPredicate_x3f_1811_ = lean_ctor_get(v_a_1749_, 6);
v_univApprox_1812_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1813_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 2);
v_cacheInferType_1814_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1804_);
v___x_1815_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1802_, v_keyedConfig_1804_);
lean_inc(v_customCanUnfoldPredicate_x3f_1811_);
lean_inc(v_synthPendingDepth_1810_);
lean_inc(v_defEqCtx_x3f_1809_);
lean_inc_ref(v_localInstances_1808_);
lean_inc_ref(v_lctx_1807_);
lean_inc(v_zetaDeltaSet_1806_);
v___x_1816_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1816_, 0, v___x_1815_);
lean_ctor_set(v___x_1816_, 1, v_zetaDeltaSet_1806_);
lean_ctor_set(v___x_1816_, 2, v_lctx_1807_);
lean_ctor_set(v___x_1816_, 3, v_localInstances_1808_);
lean_ctor_set(v___x_1816_, 4, v_defEqCtx_x3f_1809_);
lean_ctor_set(v___x_1816_, 5, v_synthPendingDepth_1810_);
lean_ctor_set(v___x_1816_, 6, v_customCanUnfoldPredicate_x3f_1811_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*7, v_trackZetaDelta_1805_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*7 + 1, v_univApprox_1812_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1813_);
lean_ctor_set_uint8(v___x_1816_, sizeof(void*)*7 + 3, v_cacheInferType_1814_);
lean_inc_ref(v_binderType_1754_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1754_, v___x_1816_, v_a_1750_, v_a_1751_, v_a_1752_);
v___x_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1817_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1816_, 7);
v___y_1777_ = v___x_1817_;
goto v___jp_1776_;
}
else
{
lean_object* v___x_1818_; 
lean_inc_ref(v_binderType_1754_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1754_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___x_1818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1818_, 0, _res.v0);
}
v___y_1777_ = v___x_1818_;
goto v___jp_1776_;
}
v___jp_1758_:
{
if (lean_ptr_tag(v___y_1760_) == 0)
{
lean_object* v_a_1761_; uint8_t v___x_1762_; lean_object* v___y_1763_; uint8_t v___y_1764_; 
v_a_1761_ = lean_ctor_get(v___y_1760_, 0);
lean_inc(v_a_1761_);
lean_dec_ref_known(v___y_1760_, 1);
v___x_1762_ = 0;
lean_inc_ref(v_binderType_1756_);
lean_inc_ref(v_binderType_1754_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_binderType_1754_, v_binderType_1756_, v___x_1762_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1763_ = _res.v0;
v___y_1764_ = _res.v1;
}
if (v___y_1764_ == 0)
{
lean_object* v___y_1765_; uint8_t v___y_1766_; 
lean_inc_ref(v_body_1757_);
lean_inc_ref(v_body_1755_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_body_1755_, v_body_1757_, v___x_1762_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1765_ = _res.v0;
v___y_1766_ = _res.v1;
}
if (v___y_1766_ == 0)
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; uint8_t v_tag_1773_; 
v___x_1767_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__1));
v___x_1768_ = lean_box(0);
v___x_1769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1769_, 0, v_a_1761_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v___x_1770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1770_, 0, v___y_1759_);
lean_ctor_set(v___x_1770_, 1, v___x_1769_);
v___x_1771_ = l_Lean_mkConst(v___x_1767_, v___x_1770_);
v___x_1772_ = l_Lean_mkApp6(v___x_1771_, v_binderType_1754_, v_binderType_1756_, v_body_1755_, v_body_1757_, v___y_1763_, v___y_1765_);
v_tag_1773_ = 0;
struct lean_results_1 _res = {v___x_1772_, v_tag_1773_};
return _res;
}
else
{
lean_dec(v___y_1763_);
lean_dec(v_a_1761_);
lean_dec(v___y_1759_);
lean_dec_ref(v_body_1757_);
lean_dec_ref(v_binderType_1756_);
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
struct lean_results_1 _res = {v___y_1765_, v___y_1766_};
return _res;
}
}
else
{
lean_dec(v_a_1761_);
lean_dec(v___y_1759_);
lean_dec_ref(v_body_1757_);
lean_dec_ref(v_binderType_1756_);
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
struct lean_results_1 _res = {v___y_1763_, v___y_1764_};
return _res;
}
}
else
{
lean_object* v_a_1774_; uint8_t v_tag_1775_; 
lean_dec(v___y_1759_);
lean_dec_ref(v_body_1757_);
lean_dec_ref(v_binderType_1756_);
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
v_a_1774_ = lean_ctor_get(v___y_1760_, 0);
lean_inc(v_a_1774_);
lean_dec_ref_known(v___y_1760_, 1);
v_tag_1775_ = 1;
struct lean_results_1 _res = {v_a_1774_, v_tag_1775_};
return _res;
}
}
v___jp_1776_:
{
if (lean_ptr_tag(v___y_1777_) == 0)
{
lean_object* v_a_1778_; lean_object* v___x_1779_; uint8_t v_transparency_1780_; uint8_t v___x_1781_; uint8_t v___x_1782_; 
v_a_1778_ = lean_ctor_get(v___y_1777_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v___y_1777_, 1);
v___x_1779_ = l_Lean_Meta_Context_config(v_a_1749_);
v_transparency_1780_ = lean_ctor_get_uint8(v___x_1779_, 9);
lean_dec_ref(v___x_1779_);
v___x_1781_ = 1;
v___x_1782_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1780_, v___x_1781_);
if (v___x_1782_ == 0)
{
lean_object* v_keyedConfig_1783_; uint8_t v_trackZetaDelta_1784_; lean_object* v_zetaDeltaSet_1785_; lean_object* v_lctx_1786_; lean_object* v_localInstances_1787_; lean_object* v_defEqCtx_x3f_1788_; lean_object* v_synthPendingDepth_1789_; lean_object* v_customCanUnfoldPredicate_x3f_1790_; uint8_t v_univApprox_1791_; uint8_t v_inTypeClassResolution_1792_; uint8_t v_cacheInferType_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v_keyedConfig_1783_ = lean_ctor_get(v_a_1749_, 0);
v_trackZetaDelta_1784_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7);
v_zetaDeltaSet_1785_ = lean_ctor_get(v_a_1749_, 1);
v_lctx_1786_ = lean_ctor_get(v_a_1749_, 2);
v_localInstances_1787_ = lean_ctor_get(v_a_1749_, 3);
v_defEqCtx_x3f_1788_ = lean_ctor_get(v_a_1749_, 4);
v_synthPendingDepth_1789_ = lean_ctor_get(v_a_1749_, 5);
v_customCanUnfoldPredicate_x3f_1790_ = lean_ctor_get(v_a_1749_, 6);
v_univApprox_1791_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1792_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 2);
v_cacheInferType_1793_ = lean_ctor_get_uint8(v_a_1749_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1783_);
v___x_1794_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1781_, v_keyedConfig_1783_);
lean_inc(v_customCanUnfoldPredicate_x3f_1790_);
lean_inc(v_synthPendingDepth_1789_);
lean_inc(v_defEqCtx_x3f_1788_);
lean_inc_ref(v_localInstances_1787_);
lean_inc_ref(v_lctx_1786_);
lean_inc(v_zetaDeltaSet_1785_);
v___x_1795_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1795_, 0, v___x_1794_);
lean_ctor_set(v___x_1795_, 1, v_zetaDeltaSet_1785_);
lean_ctor_set(v___x_1795_, 2, v_lctx_1786_);
lean_ctor_set(v___x_1795_, 3, v_localInstances_1787_);
lean_ctor_set(v___x_1795_, 4, v_defEqCtx_x3f_1788_);
lean_ctor_set(v___x_1795_, 5, v_synthPendingDepth_1789_);
lean_ctor_set(v___x_1795_, 6, v_customCanUnfoldPredicate_x3f_1790_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*7, v_trackZetaDelta_1784_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*7 + 1, v_univApprox_1791_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1792_);
lean_ctor_set_uint8(v___x_1795_, sizeof(void*)*7 + 3, v_cacheInferType_1793_);
lean_inc_ref(v_body_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_body_1755_, v___x_1795_, v_a_1750_, v_a_1751_, v_a_1752_);
v___x_1796_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1796_, 0, _res.v0);
}
lean_dec_ref_known(v___x_1795_, 7);
v___y_1759_ = v_a_1778_;
v___y_1760_ = v___x_1796_;
goto v___jp_1758_;
}
else
{
lean_object* v___x_1797_; 
lean_inc_ref(v_body_1755_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_body_1755_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___x_1797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1797_, 0, _res.v0);
}
v___y_1759_ = v_a_1778_;
v___y_1760_ = v___x_1797_;
goto v___jp_1758_;
}
}
else
{
lean_object* v_a_1798_; uint8_t v_tag_1799_; 
lean_dec_ref(v_body_1757_);
lean_dec_ref(v_binderType_1756_);
lean_dec_ref(v_body_1755_);
lean_dec_ref(v_binderType_1754_);
v_a_1798_ = lean_ctor_get(v___y_1777_, 0);
lean_inc(v_a_1798_);
lean_dec_ref_known(v___y_1777_, 1);
v_tag_1799_ = 1;
struct lean_results_1 _res = {v_a_1798_, v_tag_1799_};
return _res;
}
}
}
else
{
lean_object* v___x_1819_; 
lean_dec_ref_known(v_lhs_1740_, 3);
lean_dec_ref(v_rhs_1741_);
v___x_1819_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1819_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
}
}
else
{
lean_object* v___y_1822_; uint8_t v___y_1823_; 
lean_inc_ref(v_lhs_1740_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_useFunCC___redArg(v_lhs_1740_, v_a_1743_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1822_ = _res.v0;
v___y_1823_ = _res.v1;
}
if (v___y_1823_ == 0)
{
uint8_t v___x_1824_; 
v___x_1824_ = lean_unbox(v___y_1822_);
lean_dec(v___y_1822_);
if (v___x_1824_ == 0)
{
lean_object* v___x_1825_; lean_object* v___x_1826_; uint8_t v___x_1827_; 
v___x_1825_ = l_Lean_Expr_getAppNumArgs(v_lhs_1740_);
v___x_1826_ = l_Lean_Expr_getAppNumArgs(v_rhs_1741_);
v___x_1827_ = lean_nat_dec_eq(v___x_1826_, v___x_1825_);
lean_dec(v___x_1826_);
if (v___x_1827_ == 0)
{
lean_object* v___x_1828_; 
lean_dec(v___x_1825_);
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
v___x_1828_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__5);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_1828_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
}
else
{
lean_object* v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1852_; uint8_t v___x_1853_; 
v___x_1831_ = l_Lean_Expr_getAppFn(v_lhs_1740_);
v___x_1832_ = l_Lean_Expr_getAppFn(v_rhs_1741_);
v___x_1852_ = lean_unsigned_to_nat(2u);
v___x_1853_ = lean_nat_dec_eq(v___x_1825_, v___x_1852_);
if (v___x_1853_ == 0)
{
goto v___jp_1854_;
}
else
{
lean_object* v___x_1860_; uint8_t v___x_1861_; 
v___x_1860_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__9));
v___x_1861_ = l_Lean_Expr_isConstOf(v___x_1831_, v___x_1860_);
if (v___x_1861_ == 0)
{
goto v___jp_1854_;
}
else
{
uint8_t v___x_1862_; 
v___x_1862_ = l_Lean_Expr_isConstOf(v___x_1832_, v___x_1860_);
if (v___x_1862_ == 0)
{
goto v___jp_1854_;
}
else
{
lean_object* v___y_1863_; uint8_t v___y_1864_; 
lean_dec_ref(v___x_1832_);
lean_dec_ref(v___x_1831_);
lean_dec(v___x_1825_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr(v_lhs_1740_, v_rhs_1741_, v_heq_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1863_ = _res.v0;
v___y_1864_ = _res.v1;
}
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
struct lean_results_1 _res = {v___y_1863_, v___y_1864_};
return _res;
}
}
}
v___jp_1833_:
{
lean_object* v___y_1834_; uint8_t v___y_1835_; 
lean_inc_ref(v_rhs_1741_);
lean_inc_ref(v_lhs_1740_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isCongrDefaultProofTarget(v_lhs_1740_, v_rhs_1741_, v___x_1831_, v___x_1832_, v___x_1825_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1834_ = _res.v0;
v___y_1835_ = _res.v1;
}
lean_dec_ref(v___x_1832_);
if (v___y_1835_ == 0)
{
uint8_t v___x_1836_; 
v___x_1836_ = lean_unbox(v___y_1834_);
lean_dec(v___y_1834_);
if (v___x_1836_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof(v_lhs_1740_, v_rhs_1741_, v_heq_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
}
else
{
lean_object* v___y_1839_; uint8_t v___y_1840_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof(v_lhs_1740_, v_rhs_1741_, v_heq_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1839_ = _res.v0;
v___y_1840_ = _res.v1;
}
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
struct lean_results_1 _res = {v___y_1839_, v___y_1840_};
return _res;
}
}
else
{
uint8_t v_tag_1841_; 
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
v_tag_1841_ = 1;
struct lean_results_1 _res = {v___y_1834_, v_tag_1841_};
return _res;
}
}
v___jp_1842_:
{
lean_object* v___x_1843_; uint8_t v___x_1844_; 
v___x_1843_ = lean_unsigned_to_nat(3u);
v___x_1844_ = lean_nat_dec_eq(v___x_1825_, v___x_1843_);
if (v___x_1844_ == 0)
{
goto v___jp_1833_;
}
else
{
lean_object* v___x_1845_; uint8_t v___x_1846_; 
v___x_1845_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_isEqProof___closed__1));
v___x_1846_ = l_Lean_Expr_isConstOf(v___x_1831_, v___x_1845_);
if (v___x_1846_ == 0)
{
goto v___jp_1833_;
}
else
{
uint8_t v___x_1847_; 
v___x_1847_ = l_Lean_Expr_isConstOf(v___x_1832_, v___x_1845_);
if (v___x_1847_ == 0)
{
goto v___jp_1833_;
}
else
{
lean_object* v___y_1848_; uint8_t v___y_1849_; 
lean_dec_ref(v___x_1832_);
lean_dec_ref(v___x_1831_);
lean_dec(v___x_1825_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqCongrProof(v_lhs_1740_, v_rhs_1741_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1848_ = _res.v0;
v___y_1849_ = _res.v1;
}
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
if (v___y_1849_ == 0)
{
if (v_heq_1742_ == 0)
{
struct lean_results_1 _res = {v___y_1848_, v___y_1849_};
return _res;
}
else
{
return l_Lean_Meta_mkHEqOfEq(v___y_1848_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
}
}
else
{
struct lean_results_1 _res = {v___y_1848_, v___y_1849_};
return _res;
}
}
}
}
}
v___jp_1854_:
{
if (v___x_1853_ == 0)
{
goto v___jp_1842_;
}
else
{
lean_object* v___x_1855_; uint8_t v___x_1856_; 
v___x_1855_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___closed__7));
v___x_1856_ = l_Lean_Expr_isConstOf(v___x_1831_, v___x_1855_);
if (v___x_1856_ == 0)
{
goto v___jp_1842_;
}
else
{
uint8_t v___x_1857_; 
v___x_1857_ = l_Lean_Expr_isConstOf(v___x_1832_, v___x_1855_);
if (v___x_1857_ == 0)
{
goto v___jp_1842_;
}
else
{
lean_object* v___y_1858_; uint8_t v___y_1859_; 
lean_dec_ref(v___x_1832_);
lean_dec_ref(v___x_1831_);
lean_dec(v___x_1825_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr(v_lhs_1740_, v_rhs_1741_, v_heq_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
v___y_1858_ = _res.v0;
v___y_1859_ = _res.v1;
}
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
struct lean_results_1 _res = {v___y_1858_, v___y_1859_};
return _res;
}
}
}
}
}
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC(v_lhs_1740_, v_rhs_1741_, v_heq_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_);
}
}
else
{
uint8_t v_tag_1867_; 
lean_dec_ref(v_rhs_1741_);
lean_dec_ref(v_lhs_1740_);
v_tag_1867_ = 1;
struct lean_results_1 _res = {v___y_1822_, v_tag_1867_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof(lean_object* v_lhs_1868_, lean_object* v_rhs_1869_, lean_object* v_h_1870_, uint8_t v_flipped_1871_, uint8_t v_heq_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_){
_start:
{
lean_object* v___x_1884_; uint8_t v___x_1885_; 
v___x_1884_ = l_Lean_Meta_Grind_congrPlaceholderProof;
v___x_1885_ = lean_expr_eqv(v_h_1870_, v___x_1884_);
if (v___x_1885_ == 0)
{
lean_object* v___x_1886_; uint8_t v___x_1887_; 
v___x_1886_ = l_Lean_Meta_Grind_eqCongrSymmPlaceholderProof;
v___x_1887_ = lean_expr_eqv(v_h_1870_, v___x_1886_);
if (v___x_1887_ == 0)
{
lean_dec_ref(v_rhs_1869_);
lean_dec_ref(v_lhs_1868_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_flipProof(v_h_1870_, v_flipped_1871_, v_heq_1872_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_);
}
else
{
lean_object* v___y_1890_; uint8_t v___y_1891_; 
lean_dec_ref(v_h_1870_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqCongrSymmProof(v_lhs_1868_, v_rhs_1869_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_);
v___y_1890_ = _res.v0;
v___y_1891_ = _res.v1;
}
lean_dec_ref(v_rhs_1869_);
lean_dec_ref(v_lhs_1868_);
if (v___y_1891_ == 0)
{
if (v_heq_1872_ == 0)
{
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
else
{
return l_Lean_Meta_mkHEqOfEq(v___y_1890_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_);
}
}
else
{
struct lean_results_1 _res = {v___y_1890_, v___y_1891_};
return _res;
}
}
}
else
{
lean_dec_ref(v_h_1870_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof(v_lhs_1868_, v_rhs_1869_, v_heq_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_, v_a_1882_);
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1(void){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; 
v___x_1897_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1898_ = lean_unsigned_to_nat(29u);
v___x_1899_ = lean_unsigned_to_nat(289u);
v___x_1900_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__0));
v___x_1901_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1902_ = l_mkPanicMessageWithDecl(v___x_1901_, v___x_1900_, v___x_1899_, v___x_1898_, v___x_1897_);
return v___x_1902_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2(void){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1903_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1904_ = lean_unsigned_to_nat(35u);
v___x_1905_ = lean_unsigned_to_nat(288u);
v___x_1906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__0));
v___x_1907_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1908_ = l_mkPanicMessageWithDecl(v___x_1907_, v___x_1906_, v___x_1905_, v___x_1904_, v___x_1903_);
return v___x_1908_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo(lean_object* v_lhs_1909_, lean_object* v_common_1910_, lean_object* v_acc_1911_, uint8_t v_heq_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_){
_start:
{
size_t v___x_1924_; size_t v___x_1925_; uint8_t v___x_1926_; 
v___x_1924_ = lean_ptr_addr(v_lhs_1909_);
v___x_1925_ = lean_ptr_addr(v_common_1910_);
v___x_1926_ = lean_usize_dec_eq(v___x_1924_, v___x_1925_);
if (v___x_1926_ == 0)
{
lean_object* v___x_1927_; lean_object* v___y_1928_; uint8_t v___y_1929_; 
v___x_1927_ = lean_st_ref_get(v_a_1913_);
lean_inc_ref(v_lhs_1909_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1927_, v_lhs_1909_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
v___y_1928_ = _res.v0;
v___y_1929_ = _res.v1;
}
lean_dec(v___x_1927_);
if (v___y_1929_ == 0)
{
lean_object* v_target_x3f_1930_; 
v_target_x3f_1930_ = lean_ctor_get(v___y_1928_, 4);
lean_inc(v_target_x3f_1930_);
if (lean_obj_tag(v_target_x3f_1930_) == 1)
{
lean_object* v_proof_x3f_1931_; 
v_proof_x3f_1931_ = lean_ctor_get(v___y_1928_, 5);
lean_inc(v_proof_x3f_1931_);
if (lean_obj_tag(v_proof_x3f_1931_) == 1)
{
uint8_t v_flipped_1932_; lean_object* v_val_1933_; lean_object* v_val_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1949_; 
v_flipped_1932_ = lean_ctor_get_uint8(v___y_1928_, sizeof(void*)*12);
lean_dec(v___y_1928_);
v_val_1933_ = lean_ctor_get(v_target_x3f_1930_, 0);
lean_inc(v_val_1933_);
lean_dec_ref_known(v_target_x3f_1930_, 1);
v_val_1934_ = lean_ctor_get(v_proof_x3f_1931_, 0);
v_isSharedCheck_1949_ = !lean_is_exclusive(v_proof_x3f_1931_);
if (v_isSharedCheck_1949_ == 0)
{
v___x_1936_ = v_proof_x3f_1931_;
v_isShared_1937_ = v_isSharedCheck_1949_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_val_1934_);
lean_dec(v_proof_x3f_1931_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1949_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v___y_1938_; uint8_t v___y_1939_; 
lean_inc(v_val_1933_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof(v_lhs_1909_, v_val_1933_, v_val_1934_, v_flipped_1932_, v_heq_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
v___y_1938_ = _res.v0;
v___y_1939_ = _res.v1;
}
if (v___y_1939_ == 0)
{
lean_object* v___y_1940_; uint8_t v___y_1941_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27(v_acc_1911_, v___y_1938_, v_heq_1912_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
lean_object* v___x_1943_; 
if (v_isShared_1937_ == 0)
{
lean_ctor_set(v___x_1936_, 0, v___y_1940_);
v___x_1943_ = v___x_1936_;
goto v_reusejp_1942_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___y_1940_);
v___x_1943_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1942_;
}
v_reusejp_1942_:
{
v_lhs_1909_ = v_val_1933_;
v_acc_1911_ = v___x_1943_;
goto _start;
}
}
else
{
uint8_t v_tag_1947_; 
lean_del_object(v___x_1936_);
lean_dec(v_val_1933_);
v_tag_1947_ = 1;
struct lean_results_1 _res = {v___y_1940_, v_tag_1947_};
return _res;
}
}
else
{
uint8_t v_tag_1948_; 
lean_del_object(v___x_1936_);
lean_dec(v_val_1933_);
lean_dec(v_acc_1911_);
v_tag_1948_ = 1;
struct lean_results_1 _res = {v___y_1938_, v_tag_1948_};
return _res;
}
}
}
else
{
lean_object* v___x_1950_; 
lean_dec(v_proof_x3f_1931_);
lean_dec_ref_known(v_target_x3f_1930_, 1);
lean_dec(v___y_1928_);
lean_dec(v_acc_1911_);
lean_dec_ref(v_lhs_1909_);
v___x_1950_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(v___x_1950_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
}
}
else
{
lean_object* v___x_1953_; 
lean_dec(v_target_x3f_1930_);
lean_dec(v___y_1928_);
lean_dec(v_acc_1911_);
lean_dec_ref(v_lhs_1909_);
v___x_1953_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(v___x_1953_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_);
}
}
else
{
uint8_t v_tag_1956_; 
lean_dec(v_acc_1911_);
lean_dec_ref(v_lhs_1909_);
v_tag_1956_ = 1;
struct lean_results_1 _res = {v___y_1928_, v_tag_1956_};
return _res;
}
}
else
{
uint8_t v_tag_1957_; 
lean_dec_ref(v_lhs_1909_);
v_tag_1957_ = 0;
struct lean_results_1 _res = {v_acc_1911_, v_tag_1957_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1(void){
_start:
{
lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1959_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1960_ = lean_unsigned_to_nat(29u);
v___x_1961_ = lean_unsigned_to_nat(301u);
v___x_1962_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__0));
v___x_1963_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1964_ = l_mkPanicMessageWithDecl(v___x_1963_, v___x_1962_, v___x_1961_, v___x_1960_, v___x_1959_);
return v___x_1964_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2(void){
_start:
{
lean_object* v___x_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; 
v___x_1965_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_1966_ = lean_unsigned_to_nat(35u);
v___x_1967_ = lean_unsigned_to_nat(300u);
v___x_1968_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__0));
v___x_1969_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_1970_ = l_mkPanicMessageWithDecl(v___x_1969_, v___x_1968_, v___x_1967_, v___x_1966_, v___x_1965_);
return v___x_1970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom(lean_object* v_rhs_1971_, lean_object* v_common_1972_, lean_object* v_lhsEqCommon_x3f_1973_, uint8_t v_heq_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_){
_start:
{
size_t v___x_1986_; size_t v___x_1987_; uint8_t v___x_1988_; 
v___x_1986_ = lean_ptr_addr(v_rhs_1971_);
v___x_1987_ = lean_ptr_addr(v_common_1972_);
v___x_1988_ = lean_usize_dec_eq(v___x_1986_, v___x_1987_);
if (v___x_1988_ == 0)
{
lean_object* v___x_1989_; lean_object* v___y_1990_; uint8_t v___y_1991_; 
v___x_1989_ = lean_st_ref_get(v_a_1975_);
lean_inc_ref(v_rhs_1971_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1989_, v_rhs_1971_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
lean_dec(v___x_1989_);
if (v___y_1991_ == 0)
{
lean_object* v_target_x3f_1992_; 
v_target_x3f_1992_ = lean_ctor_get(v___y_1990_, 4);
lean_inc(v_target_x3f_1992_);
if (lean_obj_tag(v_target_x3f_1992_) == 1)
{
lean_object* v_proof_x3f_1993_; 
v_proof_x3f_1993_ = lean_ctor_get(v___y_1990_, 5);
lean_inc(v_proof_x3f_1993_);
if (lean_obj_tag(v_proof_x3f_1993_) == 1)
{
uint8_t v_flipped_1994_; lean_object* v_val_1995_; lean_object* v_val_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2015_; 
v_flipped_1994_ = lean_ctor_get_uint8(v___y_1990_, sizeof(void*)*12);
lean_dec(v___y_1990_);
v_val_1995_ = lean_ctor_get(v_target_x3f_1992_, 0);
lean_inc(v_val_1995_);
lean_dec_ref_known(v_target_x3f_1992_, 1);
v_val_1996_ = lean_ctor_get(v_proof_x3f_1993_, 0);
v_isSharedCheck_2015_ = !lean_is_exclusive(v_proof_x3f_1993_);
if (v_isSharedCheck_2015_ == 0)
{
v___x_1998_ = v_proof_x3f_1993_;
v_isShared_1999_ = v_isSharedCheck_2015_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_val_1996_);
lean_dec(v_proof_x3f_1993_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2015_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
uint8_t v___y_2001_; 
if (v_flipped_1994_ == 0)
{
uint8_t v___x_2014_; 
v___x_2014_ = 1;
v___y_2001_ = v___x_2014_;
goto v___jp_2000_;
}
else
{
v___y_2001_ = v___x_1988_;
goto v___jp_2000_;
}
v___jp_2000_:
{
lean_object* v___y_2002_; uint8_t v___y_2003_; 
lean_inc(v_val_1995_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof(v_val_1995_, v_rhs_1971_, v_val_1996_, v___y_2001_, v_heq_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
v___y_2002_ = _res.v0;
v___y_2003_ = _res.v1;
}
if (v___y_2003_ == 0)
{
lean_object* v___y_2004_; uint8_t v___y_2005_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom(v_val_1995_, v_common_1972_, v_lhsEqCommon_x3f_1973_, v_heq_1974_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
v___y_2004_ = _res.v0;
v___y_2005_ = _res.v1;
}
if (v___y_2005_ == 0)
{
lean_object* v___y_2006_; uint8_t v___y_2007_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkTrans_x27(v___y_2004_, v___y_2002_, v_heq_1974_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
lean_object* v___x_2009_; 
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 0, v___y_2006_);
v___x_2009_ = v___x_1998_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2011_; 
v_reuseFailAlloc_2011_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2011_, 0, v___y_2006_);
v___x_2009_ = v_reuseFailAlloc_2011_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
uint8_t v_tag_2010_; 
v_tag_2010_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2010_};
return _res;
}
}
else
{
uint8_t v_tag_2012_; 
lean_del_object(v___x_1998_);
v_tag_2012_ = 1;
struct lean_results_1 _res = {v___y_2006_, v_tag_2012_};
return _res;
}
}
else
{
lean_dec(v___y_2002_);
lean_del_object(v___x_1998_);
struct lean_results_1 _res = {v___y_2004_, v___y_2005_};
return _res;
}
}
else
{
uint8_t v_tag_2013_; 
lean_del_object(v___x_1998_);
lean_dec(v_val_1995_);
lean_dec(v_lhsEqCommon_x3f_1973_);
v_tag_2013_ = 1;
struct lean_results_1 _res = {v___y_2002_, v_tag_2013_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2016_; 
lean_dec(v_proof_x3f_1993_);
lean_dec_ref_known(v_target_x3f_1992_, 1);
lean_dec(v___y_1990_);
lean_dec(v_lhsEqCommon_x3f_1973_);
lean_dec_ref(v_rhs_1971_);
v___x_2016_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(v___x_2016_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
}
}
else
{
lean_object* v___x_2019_; 
lean_dec(v_target_x3f_1992_);
lean_dec(v___y_1990_);
lean_dec(v_lhsEqCommon_x3f_1973_);
lean_dec_ref(v_rhs_1971_);
v___x_2019_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom_spec__5(v___x_2019_, v_a_1975_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_, v_a_1982_, v_a_1983_, v_a_1984_);
}
}
else
{
uint8_t v_tag_2022_; 
lean_dec(v_lhsEqCommon_x3f_1973_);
lean_dec_ref(v_rhs_1971_);
v_tag_2022_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_2022_};
return _res;
}
}
else
{
uint8_t v_tag_2023_; 
lean_dec_ref(v_rhs_1971_);
v_tag_2023_ = 0;
struct lean_results_1 _res = {v_lhsEqCommon_x3f_1973_, v_tag_2023_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; 
v___x_2024_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_2025_ = lean_unsigned_to_nat(72u);
v___x_2026_ = lean_unsigned_to_nat(322u);
v___x_2027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__0));
v___x_2028_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_2029_ = l_mkPanicMessageWithDecl(v___x_2028_, v___x_2027_, v___x_2026_, v___x_2025_, v___x_2024_);
return v___x_2029_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(lean_object* v_lhs_2030_, lean_object* v_rhs_2031_, uint8_t v_heq_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_){
_start:
{
size_t v___x_2044_; size_t v___x_2045_; uint8_t v___x_2046_; 
v___x_2044_ = lean_ptr_addr(v_lhs_2030_);
v___x_2045_ = lean_ptr_addr(v_rhs_2031_);
v___x_2046_ = lean_usize_dec_eq(v___x_2044_, v___x_2045_);
if (v___x_2046_ == 0)
{
lean_object* v___y_2047_; uint8_t v___y_2048_; 
lean_inc_ref(v_lhs_2030_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_lhs_2030_, v_a_2033_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
if (v___y_2048_ == 0)
{
uint8_t v_heqProofs_2049_; lean_object* v___x_2050_; lean_object* v___y_2051_; uint8_t v___y_2052_; 
v_heqProofs_2049_ = lean_ctor_get_uint8(v___y_2047_, sizeof(void*)*12 + 4);
lean_dec(v___y_2047_);
v___x_2050_ = lean_st_ref_get(v_a_2033_);
lean_inc_ref(v_lhs_2030_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2050_, v_lhs_2030_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2051_ = _res.v0;
v___y_2052_ = _res.v1;
}
lean_dec(v___x_2050_);
if (v___y_2052_ == 0)
{
lean_object* v___x_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v___x_2053_ = lean_st_ref_get(v_a_2033_);
lean_inc_ref(v_rhs_2031_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2053_, v_rhs_2031_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
lean_dec(v___x_2053_);
if (v___y_2055_ == 0)
{
lean_object* v_root_2056_; lean_object* v_root_2057_; size_t v___x_2058_; size_t v___x_2059_; uint8_t v___x_2060_; 
v_root_2056_ = lean_ctor_get(v___y_2051_, 2);
lean_inc_ref(v_root_2056_);
lean_dec(v___y_2051_);
v_root_2057_ = lean_ctor_get(v___y_2054_, 2);
lean_inc_ref(v_root_2057_);
lean_dec(v___y_2054_);
v___x_2058_ = lean_ptr_addr(v_root_2056_);
lean_dec_ref(v_root_2056_);
v___x_2059_ = lean_ptr_addr(v_root_2057_);
lean_dec_ref(v_root_2057_);
v___x_2060_ = lean_usize_dec_eq(v___x_2058_, v___x_2059_);
if (v___x_2060_ == 0)
{
lean_object* v___x_2061_; 
lean_dec_ref(v_rhs_2031_);
lean_dec_ref(v_lhs_2030_);
v___x_2061_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_2061_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
}
else
{
lean_object* v___y_2064_; uint8_t v___y_2065_; 
lean_inc_ref(v_rhs_2031_);
lean_inc_ref(v_lhs_2030_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon(v_lhs_2030_, v_rhs_2031_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2064_ = _res.v0;
v___y_2065_ = _res.v1;
}
if (v___y_2065_ == 0)
{
lean_object* v___x_2066_; lean_object* v___y_2067_; uint8_t v___y_2068_; 
v___x_2066_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo(v_lhs_2030_, v___y_2064_, v___x_2066_, v_heqProofs_2049_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2067_ = _res.v0;
v___y_2068_ = _res.v1;
}
if (v___y_2068_ == 0)
{
lean_object* v___y_2069_; uint8_t v___y_2070_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom(v_rhs_2031_, v___y_2064_, v___y_2067_, v_heqProofs_2049_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
lean_dec(v___y_2064_);
if (v___y_2070_ == 0)
{
if (lean_obj_tag(v___y_2069_) == 1)
{
lean_object* v_val_2071_; 
v_val_2071_ = lean_ctor_get(v___y_2069_, 0);
lean_inc(v_val_2071_);
lean_dec_ref_known(v___y_2069_, 1);
if (v_heqProofs_2049_ == 0)
{
if (v_heq_2032_ == 0)
{
uint8_t v_tag_2077_; 
v_tag_2077_ = 0;
struct lean_results_1 _res = {v_val_2071_, v_tag_2077_};
return _res;
}
else
{
goto v___jp_2072_;
}
}
else
{
if (v_heq_2032_ == 0)
{
goto v___jp_2072_;
}
else
{
uint8_t v_tag_2078_; 
v_tag_2078_ = 0;
struct lean_results_1 _res = {v_val_2071_, v_tag_2078_};
return _res;
}
}
v___jp_2072_:
{
if (v_heq_2032_ == 0)
{
return l_Lean_Meta_mkEqOfHEq(v_val_2071_, v_heq_2032_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
}
else
{
return l_Lean_Meta_mkHEqOfEq(v_val_2071_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
}
}
}
else
{
lean_object* v___x_2079_; 
lean_dec(v___y_2069_);
v___x_2079_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_2079_, v_a_2033_, v_a_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
}
}
else
{
uint8_t v_tag_2082_; 
v_tag_2082_ = 1;
struct lean_results_1 _res = {v___y_2069_, v_tag_2082_};
return _res;
}
}
else
{
uint8_t v_tag_2083_; 
lean_dec(v___y_2064_);
lean_dec_ref(v_rhs_2031_);
v_tag_2083_ = 1;
struct lean_results_1 _res = {v___y_2067_, v_tag_2083_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_2031_);
lean_dec_ref(v_lhs_2030_);
struct lean_results_1 _res = {v___y_2064_, v___y_2065_};
return _res;
}
}
}
else
{
uint8_t v_tag_2084_; 
lean_dec(v___y_2051_);
lean_dec_ref(v_rhs_2031_);
lean_dec_ref(v_lhs_2030_);
v_tag_2084_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2084_};
return _res;
}
}
else
{
uint8_t v_tag_2085_; 
lean_dec_ref(v_rhs_2031_);
lean_dec_ref(v_lhs_2030_);
v_tag_2085_ = 1;
struct lean_results_1 _res = {v___y_2051_, v_tag_2085_};
return _res;
}
}
else
{
uint8_t v_tag_2086_; 
lean_dec_ref(v_rhs_2031_);
lean_dec_ref(v_lhs_2030_);
v_tag_2086_ = 1;
struct lean_results_1 _res = {v___y_2047_, v_tag_2086_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_2031_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkRefl(v_lhs_2030_, v_heq_2032_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(lean_object* v_thm_2089_, lean_object* v_lhs_2090_, lean_object* v_rhs_2091_, lean_object* v_i_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_){
_start:
{
lean_object* v___x_2104_; uint8_t v___x_2105_; 
v___x_2104_ = lean_unsigned_to_nat(0u);
v___x_2105_ = lean_nat_dec_lt(v___x_2104_, v_i_2092_);
if (v___x_2105_ == 0)
{
lean_object* v_proof_2106_; uint8_t v_tag_2107_; 
v_proof_2106_ = lean_ctor_get(v_thm_2089_, 1);
v_tag_2107_ = 0;
lean_inc_ref(v_proof_2106_);
struct lean_results_1 _res = {v_proof_2106_, v_tag_2107_};
return _res;
}
else
{
uint8_t v___x_2108_; lean_object* v___x_2109_; lean_object* v_i_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
v___x_2108_ = 0;
v___x_2109_ = lean_unsigned_to_nat(1u);
v_i_2110_ = lean_nat_sub(v_i_2092_, v___x_2109_);
v___x_2111_ = l_Lean_Expr_appFn_x21(v_lhs_2090_);
v___x_2112_ = l_Lean_Expr_appFn_x21(v_rhs_2091_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(v_thm_2089_, v___x_2111_, v___x_2112_, v_i_2110_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
lean_dec_ref(v___x_2112_);
lean_dec_ref(v___x_2111_);
if (v___y_2114_ == 0)
{
lean_object* v_argKinds_2115_; lean_object* v___x_2116_; lean_object* v___x_2117_; uint8_t v___y_2119_; lean_object* v___x_2124_; lean_object* v___x_2125_; uint8_t v___x_2126_; 
v_argKinds_2115_ = lean_ctor_get(v_thm_2089_, 2);
v___x_2116_ = l_Lean_Expr_appArg_x21(v_lhs_2090_);
v___x_2117_ = l_Lean_Expr_appArg_x21(v_rhs_2091_);
v___x_2124_ = lean_box(v___x_2108_);
v___x_2125_ = lean_array_get(v___x_2124_, v_argKinds_2115_, v_i_2110_);
lean_dec(v_i_2110_);
lean_dec(v___x_2124_);
v___x_2126_ = lean_unbox(v___x_2125_);
lean_dec(v___x_2125_);
if (v___x_2126_ == 4)
{
v___y_2119_ = v___x_2105_;
goto v___jp_2118_;
}
else
{
uint8_t v___x_2127_; 
v___x_2127_ = 0;
v___y_2119_ = v___x_2127_;
goto v___jp_2118_;
}
v___jp_2118_:
{
lean_object* v___y_2120_; uint8_t v___y_2121_; 
lean_inc_ref(v___x_2117_);
lean_inc_ref(v___x_2116_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v___x_2116_, v___x_2117_, v___y_2119_, v_a_2093_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_);
v___y_2120_ = _res.v0;
v___y_2121_ = _res.v1;
}
if (v___y_2121_ == 0)
{
lean_object* v___x_2122_; uint8_t v_tag_2123_; 
v___x_2122_ = l_Lean_mkApp3(v___y_2113_, v___x_2116_, v___x_2117_, v___y_2120_);
v_tag_2123_ = 0;
struct lean_results_1 _res = {v___x_2122_, v_tag_2123_};
return _res;
}
else
{
lean_dec_ref(v___x_2117_);
lean_dec_ref(v___x_2116_);
lean_dec(v___y_2113_);
struct lean_results_1 _res = {v___y_2120_, v___y_2121_};
return _res;
}
}
}
else
{
lean_dec(v_i_2110_);
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(lean_object* v_f_2131_, lean_object* v_g_2132_, lean_object* v_numArgs_2133_, lean_object* v_lhs_2134_, lean_object* v_rhs_2135_, uint8_t v_heq_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v___y_2148_; uint8_t v___y_2149_; 
lean_inc(v_numArgs_2133_);
lean_inc_ref(v_f_2131_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkHCongrWithArity___redArg(v_f_2131_, v_numArgs_2133_, v_a_2140_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v___y_2148_ = _res.v0;
v___y_2149_ = _res.v1;
}
if (v___y_2149_ == 0)
{
lean_object* v_argKinds_2150_; lean_object* v___x_2151_; uint8_t v___x_2152_; 
v_argKinds_2150_ = lean_ctor_get(v___y_2148_, 2);
v___x_2151_ = lean_array_get_size(v_argKinds_2150_);
v___x_2152_ = lean_nat_dec_eq(v___x_2151_, v_numArgs_2133_);
if (v___x_2152_ == 0)
{
lean_object* v___x_2153_; 
lean_dec(v___y_2148_);
lean_dec_ref(v_rhs_2135_);
lean_dec_ref(v_lhs_2134_);
lean_dec(v_numArgs_2133_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
v___x_2153_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_2153_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
}
else
{
lean_object* v___y_2156_; uint8_t v___y_2157_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(v___y_2148_, v_lhs_2134_, v_rhs_2135_, v_numArgs_2133_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v___y_2156_ = _res.v0;
v___y_2157_ = _res.v1;
}
lean_dec(v___y_2148_);
if (v___y_2157_ == 0)
{
size_t v___x_2158_; size_t v___x_2159_; uint8_t v___x_2160_; 
v___x_2158_ = lean_ptr_addr(v_f_2131_);
v___x_2159_ = lean_ptr_addr(v_g_2132_);
v___x_2160_ = lean_usize_dec_eq(v___x_2158_, v___x_2159_);
if (v___x_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___f_2163_; lean_object* v___x_2164_; lean_object* v___y_2165_; uint8_t v___y_2166_; 
v___x_2161_ = lean_box(v___x_2160_);
v___x_2162_ = lean_box(v___x_2152_);
v___f_2163_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___lam__0___boxed), 17, 5);
lean_closure_set(v___f_2163_, 0, v_lhs_2134_);
lean_closure_set(v___f_2163_, 1, v___x_2161_);
lean_closure_set(v___f_2163_, 2, v___x_2162_);
lean_closure_set(v___f_2163_, 3, v_numArgs_2133_);
lean_closure_set(v___f_2163_, 4, v_rhs_2135_);
v___x_2164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___closed__4));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_2164_, v_a_2145_, v_a_2146_);
v___y_2165_ = _res.v0;
v___y_2166_ = _res.v1;
}
if (v___y_2166_ == 0)
{
lean_object* v___x_2167_; 
lean_inc_ref(v_f_2131_);
v___x_2167_ = lean_infer_type(v_f_2131_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
if (lean_ptr_tag(v___x_2167_) == 0)
{
lean_object* v_a_2168_; lean_object* v___y_2169_; uint8_t v___y_2170_; 
v_a_2168_ = lean_ctor_get(v___x_2167_, 0);
lean_inc(v_a_2168_);
lean_dec_ref_known(v___x_2167_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg(v___y_2165_, v_a_2168_, v___f_2163_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v___y_2169_ = _res.v0;
v___y_2170_ = _res.v1;
}
if (v___y_2170_ == 0)
{
lean_object* v___y_2171_; uint8_t v___y_2172_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_f_2131_, v_g_2132_, v___x_2160_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v___y_2171_ = _res.v0;
v___y_2172_ = _res.v1;
}
if (v___y_2172_ == 0)
{
lean_object* v___y_2173_; uint8_t v___y_2174_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___y_2169_, v___y_2156_, v___y_2171_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
v___y_2173_ = _res.v0;
v___y_2174_ = _res.v1;
}
if (v___y_2174_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v___y_2173_, v_heq_2136_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
}
else
{
struct lean_results_1 _res = {v___y_2173_, v___y_2174_};
return _res;
}
}
else
{
lean_dec(v___y_2169_);
lean_dec(v___y_2156_);
struct lean_results_1 _res = {v___y_2171_, v___y_2172_};
return _res;
}
}
else
{
lean_dec(v___y_2156_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
struct lean_results_1 _res = {v___y_2169_, v___y_2170_};
return _res;
}
}
else
{
lean_dec(v___y_2165_);
lean_dec_ref(v___f_2163_);
lean_dec(v___y_2156_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2167_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2167_);
lean_dec_ref(v___x_2167_);
return _res;
}
}
else
{
uint8_t v_tag_2177_; 
lean_dec_ref(v___f_2163_);
lean_dec(v___y_2156_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v___y_2165_, v_tag_2177_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_2135_);
lean_dec_ref(v_lhs_2134_);
lean_dec(v_numArgs_2133_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqOfHEqIfNeeded(v___y_2156_, v_heq_2136_, v_a_2143_, v_a_2144_, v_a_2145_, v_a_2146_);
}
}
else
{
lean_dec_ref(v_rhs_2135_);
lean_dec_ref(v_lhs_2134_);
lean_dec(v_numArgs_2133_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
struct lean_results_1 _res = {v___y_2156_, v___y_2157_};
return _res;
}
}
}
else
{
uint8_t v_tag_2180_; 
lean_dec_ref(v_rhs_2135_);
lean_dec_ref(v_lhs_2134_);
lean_dec(v_numArgs_2133_);
lean_dec_ref(v_g_2132_);
lean_dec_ref(v_f_2131_);
v_tag_2180_ = 1;
struct lean_results_1 _res = {v___y_2148_, v_tag_2180_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1(void){
_start:
{
lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; 
v___x_2182_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_2183_ = lean_unsigned_to_nat(27u);
v___x_2184_ = lean_unsigned_to_nat(237u);
v___x_2185_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__0));
v___x_2186_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_2187_ = l_mkPanicMessageWithDecl(v___x_2186_, v___x_2185_, v___x_2184_, v___x_2183_, v___x_2182_);
return v___x_2187_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; 
v___x_2188_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__2));
v___x_2189_ = lean_unsigned_to_nat(27u);
v___x_2190_ = lean_unsigned_to_nat(236u);
v___x_2191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__0));
v___x_2192_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__4___redArg___closed__0));
v___x_2193_ = l_mkPanicMessageWithDecl(v___x_2192_, v___x_2191_, v___x_2190_, v___x_2189_, v___x_2188_);
return v___x_2193_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go(lean_object* v_lhs_2194_, lean_object* v_rhs_2195_, uint8_t v_heq_2196_, lean_object* v_e_u2081_2197_, lean_object* v_e_u2082_2198_, lean_object* v_numArgs_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_, lean_object* v_a_2202_, lean_object* v_a_2203_, lean_object* v_a_2204_, lean_object* v_a_2205_, lean_object* v_a_2206_, lean_object* v_a_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_){
_start:
{
if (lean_ptr_tag(v_e_u2081_2197_) == 5)
{
if (lean_ptr_tag(v_e_u2082_2198_) == 5)
{
lean_object* v_fn_2211_; lean_object* v_fn_2212_; lean_object* v___x_2213_; lean_object* v_numArgs_2214_; size_t v___x_2215_; size_t v___x_2216_; uint8_t v___x_2217_; 
v_fn_2211_ = lean_ctor_get(v_e_u2081_2197_, 0);
lean_inc_ref(v_fn_2211_);
lean_dec_ref_known(v_e_u2081_2197_, 2);
v_fn_2212_ = lean_ctor_get(v_e_u2082_2198_, 0);
lean_inc_ref(v_fn_2212_);
lean_dec_ref_known(v_e_u2082_2198_, 2);
v___x_2213_ = lean_unsigned_to_nat(1u);
v_numArgs_2214_ = lean_nat_add(v_numArgs_2199_, v___x_2213_);
lean_dec(v_numArgs_2199_);
v___x_2215_ = lean_ptr_addr(v_fn_2211_);
v___x_2216_ = lean_ptr_addr(v_fn_2212_);
v___x_2217_ = lean_usize_dec_eq(v___x_2215_, v___x_2216_);
if (v___x_2217_ == 0)
{
lean_object* v___y_2218_; uint8_t v___y_2219_; 
lean_inc_ref(v_fn_2212_);
lean_inc_ref(v_fn_2211_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameTypeI(v_fn_2211_, v_fn_2212_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_);
v___y_2218_ = _res.v0;
v___y_2219_ = _res.v1;
}
if (v___y_2219_ == 0)
{
uint8_t v___x_2220_; 
v___x_2220_ = lean_unbox(v___y_2218_);
lean_dec(v___y_2218_);
if (v___x_2220_ == 0)
{
v_e_u2081_2197_ = v_fn_2211_;
v_e_u2082_2198_ = v_fn_2212_;
v_numArgs_2199_ = v_numArgs_2214_;
goto _start;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(v_fn_2211_, v_fn_2212_, v_numArgs_2214_, v_lhs_2194_, v_rhs_2195_, v_heq_2196_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_);
}
}
else
{
uint8_t v_tag_2225_; 
lean_dec(v_numArgs_2214_);
lean_dec_ref(v_fn_2212_);
lean_dec_ref(v_fn_2211_);
lean_dec_ref(v_rhs_2195_);
lean_dec_ref(v_lhs_2194_);
v_tag_2225_ = 1;
struct lean_results_1 _res = {v___y_2218_, v_tag_2225_};
return _res;
}
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(v_fn_2211_, v_fn_2212_, v_numArgs_2214_, v_lhs_2194_, v_rhs_2195_, v_heq_2196_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_);
}
}
else
{
lean_object* v___x_2228_; 
lean_dec_ref_known(v_e_u2081_2197_, 2);
lean_dec(v_numArgs_2199_);
lean_dec_ref(v_e_u2082_2198_);
lean_dec_ref(v_rhs_2195_);
lean_dec_ref(v_lhs_2194_);
v___x_2228_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__1);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_2228_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_);
}
}
else
{
lean_object* v___x_2231_; 
lean_dec(v_numArgs_2199_);
lean_dec_ref(v_e_u2082_2198_);
lean_dec_ref(v_e_u2081_2197_);
lean_dec_ref(v_rhs_2195_);
lean_dec_ref(v_lhs_2194_);
v___x_2231_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___closed__2);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_findCommon_spec__5(v___x_2231_, v_a_2200_, v_a_2201_, v_a_2202_, v_a_2203_, v_a_2204_, v_a_2205_, v_a_2206_, v_a_2207_, v_a_2208_, v_a_2209_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC(lean_object* v_lhs_2234_, lean_object* v_rhs_2235_, uint8_t v_heq_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_, lean_object* v_a_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_, lean_object* v_a_2243_, lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_){
_start:
{
lean_object* v___x_2248_; 
v___x_2248_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_rhs_2235_);
lean_inc_ref(v_lhs_2234_);
return l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go(v_lhs_2234_, v_rhs_2235_, v_heq_2236_, v_lhs_2234_, v_rhs_2235_, v___x_2248_, v_a_2237_, v_a_2238_, v_a_2239_, v_a_2240_, v_a_2241_, v_a_2242_, v_a_2243_, v_a_2244_, v_a_2245_, v_a_2246_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC___boxed(lean_object* v_lhs_2251_, lean_object* v_rhs_2252_, lean_object* v_heq_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_, lean_object* v_a_2257_, lean_object* v_a_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_){
_start:
{
uint8_t v_heq_boxed_2265_; lean_object* v_res_2266_; 
v_heq_boxed_2265_ = lean_unbox(v_heq_2253_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC(v_lhs_2251_, v_rhs_2252_, v_heq_boxed_2265_, v_a_2254_, v_a_2255_, v_a_2256_, v_a_2257_, v_a_2258_, v_a_2259_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_);
v_res_2266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2266_, 0, _res.v0);
}
lean_dec(v_a_2263_);
lean_dec_ref(v_a_2262_);
lean_dec(v_a_2261_);
lean_dec_ref(v_a_2260_);
lean_dec(v_a_2259_);
lean_dec_ref(v_a_2258_);
lean_dec(v_a_2257_);
lean_dec_ref(v_a_2256_);
lean_dec(v_a_2255_);
lean_dec(v_a_2254_);
return v_res_2266_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr___boxed(lean_object* v_lhs_2267_, lean_object* v_rhs_2268_, lean_object* v_heq_2269_, lean_object* v_a_2270_, lean_object* v_a_2271_, lean_object* v_a_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_, lean_object* v_a_2280_){
_start:
{
uint8_t v_heq_boxed_2281_; lean_object* v_res_2282_; 
v_heq_boxed_2281_ = lean_unbox(v_heq_2269_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedDecidableCongr(v_lhs_2267_, v_rhs_2268_, v_heq_boxed_2281_, v_a_2270_, v_a_2271_, v_a_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_, v_a_2278_, v_a_2279_);
v_res_2282_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2282_, 0, _res.v0);
}
lean_dec(v_a_2279_);
lean_dec_ref(v_a_2278_);
lean_dec(v_a_2277_);
lean_dec_ref(v_a_2276_);
lean_dec(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
lean_dec_ref(v_a_2272_);
lean_dec(v_a_2271_);
lean_dec(v_a_2270_);
lean_dec_ref(v_rhs_2268_);
lean_dec_ref(v_lhs_2267_);
return v_res_2282_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr___boxed(lean_object* v_lhs_2283_, lean_object* v_rhs_2284_, lean_object* v_heq_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_){
_start:
{
uint8_t v_heq_boxed_2297_; lean_object* v_res_2298_; 
v_heq_boxed_2297_ = lean_unbox(v_heq_2285_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkNestedProofCongr(v_lhs_2283_, v_rhs_2284_, v_heq_boxed_2297_, v_a_2286_, v_a_2287_, v_a_2288_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_);
v_res_2298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2298_, 0, _res.v0);
}
lean_dec(v_a_2295_);
lean_dec_ref(v_a_2294_);
lean_dec(v_a_2293_);
lean_dec_ref(v_a_2292_);
lean_dec(v_a_2291_);
lean_dec_ref(v_a_2290_);
lean_dec(v_a_2289_);
lean_dec_ref(v_a_2288_);
lean_dec(v_a_2287_);
lean_dec(v_a_2286_);
lean_dec_ref(v_rhs_2284_);
lean_dec_ref(v_lhs_2283_);
return v_res_2298_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof___boxed(lean_object* v_lhs_2299_, lean_object* v_rhs_2300_, lean_object* v_h_2301_, lean_object* v_flipped_2302_, lean_object* v_heq_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_){
_start:
{
uint8_t v_flipped_boxed_2315_; uint8_t v_heq_boxed_2316_; lean_object* v_res_2317_; 
v_flipped_boxed_2315_ = lean_unbox(v_flipped_2302_);
v_heq_boxed_2316_ = lean_unbox(v_heq_2303_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_realizeEqProof(v_lhs_2299_, v_rhs_2300_, v_h_2301_, v_flipped_boxed_2315_, v_heq_boxed_2316_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_, v_a_2313_);
v_res_2317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2317_, 0, _res.v0);
}
lean_dec(v_a_2313_);
lean_dec_ref(v_a_2312_);
lean_dec(v_a_2311_);
lean_dec_ref(v_a_2310_);
lean_dec(v_a_2309_);
lean_dec_ref(v_a_2308_);
lean_dec(v_a_2307_);
lean_dec_ref(v_a_2306_);
lean_dec(v_a_2305_);
lean_dec(v_a_2304_);
return v_res_2317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof___boxed(lean_object* v_lhs_2318_, lean_object* v_rhs_2319_, lean_object* v_heq_2320_, lean_object* v_a_2321_, lean_object* v_a_2322_, lean_object* v_a_2323_, lean_object* v_a_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_){
_start:
{
uint8_t v_heq_boxed_2332_; lean_object* v_res_2333_; 
v_heq_boxed_2332_ = lean_unbox(v_heq_2320_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof(v_lhs_2318_, v_rhs_2319_, v_heq_boxed_2332_, v_a_2321_, v_a_2322_, v_a_2323_, v_a_2324_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_);
v_res_2333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2333_, 0, _res.v0);
}
lean_dec(v_a_2330_);
lean_dec_ref(v_a_2329_);
lean_dec(v_a_2328_);
lean_dec_ref(v_a_2327_);
lean_dec(v_a_2326_);
lean_dec_ref(v_a_2325_);
lean_dec(v_a_2324_);
lean_dec_ref(v_a_2323_);
lean_dec(v_a_2322_);
lean_dec(v_a_2321_);
lean_dec_ref(v_rhs_2319_);
lean_dec_ref(v_lhs_2318_);
return v_res_2333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper___boxed(lean_object* v_thm_2334_, lean_object* v_lhs_2335_, lean_object* v_rhs_2336_, lean_object* v_i_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_, lean_object* v_a_2348_){
_start:
{
lean_object* v_res_2349_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProofHelper(v_thm_2334_, v_lhs_2335_, v_rhs_2336_, v_i_2337_, v_a_2338_, v_a_2339_, v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_);
v_res_2349_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2349_, 0, _res.v0);
}
lean_dec(v_a_2347_);
lean_dec_ref(v_a_2346_);
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_a_2342_);
lean_dec(v_a_2341_);
lean_dec_ref(v_a_2340_);
lean_dec(v_a_2339_);
lean_dec(v_a_2338_);
lean_dec(v_i_2337_);
lean_dec_ref(v_rhs_2336_);
lean_dec_ref(v_lhs_2335_);
lean_dec_ref(v_thm_2334_);
return v_res_2349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go___boxed(lean_object** _args){
lean_object* v_lhs_2350_ = _args[0];
lean_object* v_rhs_2351_ = _args[1];
lean_object* v_heq_2352_ = _args[2];
lean_object* v_e_u2081_2353_ = _args[3];
lean_object* v_e_u2082_2354_ = _args[4];
lean_object* v_numArgs_2355_ = _args[5];
lean_object* v_a_2356_ = _args[6];
lean_object* v_a_2357_ = _args[7];
lean_object* v_a_2358_ = _args[8];
lean_object* v_a_2359_ = _args[9];
lean_object* v_a_2360_ = _args[10];
lean_object* v_a_2361_ = _args[11];
lean_object* v_a_2362_ = _args[12];
lean_object* v_a_2363_ = _args[13];
lean_object* v_a_2364_ = _args[14];
lean_object* v_a_2365_ = _args[15];
lean_object* v_a_2366_ = _args[16];
_start:
{
uint8_t v_heq_boxed_2367_; lean_object* v_res_2368_; 
v_heq_boxed_2367_ = lean_unbox(v_heq_2352_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProofFunCC_go(v_lhs_2350_, v_rhs_2351_, v_heq_boxed_2367_, v_e_u2081_2353_, v_e_u2082_2354_, v_numArgs_2355_, v_a_2356_, v_a_2357_, v_a_2358_, v_a_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_);
v_res_2368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2368_, 0, _res.v0);
}
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec_ref(v_a_2360_);
lean_dec(v_a_2359_);
lean_dec_ref(v_a_2358_);
lean_dec(v_a_2357_);
lean_dec(v_a_2356_);
return v_res_2368_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo___boxed(lean_object* v_lhs_2369_, lean_object* v_common_2370_, lean_object* v_acc_2371_, lean_object* v_heq_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_, lean_object* v_a_2379_, lean_object* v_a_2380_, lean_object* v_a_2381_, lean_object* v_a_2382_, lean_object* v_a_2383_){
_start:
{
uint8_t v_heq_boxed_2384_; lean_object* v_res_2385_; 
v_heq_boxed_2384_ = lean_unbox(v_heq_2372_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofTo(v_lhs_2369_, v_common_2370_, v_acc_2371_, v_heq_boxed_2384_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_, v_a_2379_, v_a_2380_, v_a_2381_, v_a_2382_);
v_res_2385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2385_, 0, _res.v0);
}
lean_dec(v_a_2382_);
lean_dec_ref(v_a_2381_);
lean_dec(v_a_2380_);
lean_dec_ref(v_a_2379_);
lean_dec(v_a_2378_);
lean_dec_ref(v_a_2377_);
lean_dec(v_a_2376_);
lean_dec_ref(v_a_2375_);
lean_dec(v_a_2374_);
lean_dec(v_a_2373_);
lean_dec_ref(v_common_2370_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27___boxed(lean_object** _args){
lean_object* v_f_2386_ = _args[0];
lean_object* v_g_2387_ = _args[1];
lean_object* v_numArgs_2388_ = _args[2];
lean_object* v_lhs_2389_ = _args[3];
lean_object* v_rhs_2390_ = _args[4];
lean_object* v_heq_2391_ = _args[5];
lean_object* v_a_2392_ = _args[6];
lean_object* v_a_2393_ = _args[7];
lean_object* v_a_2394_ = _args[8];
lean_object* v_a_2395_ = _args[9];
lean_object* v_a_2396_ = _args[10];
lean_object* v_a_2397_ = _args[11];
lean_object* v_a_2398_ = _args[12];
lean_object* v_a_2399_ = _args[13];
lean_object* v_a_2400_ = _args[14];
lean_object* v_a_2401_ = _args[15];
lean_object* v_a_2402_ = _args[16];
_start:
{
uint8_t v_heq_boxed_2403_; lean_object* v_res_2404_; 
v_heq_boxed_2403_ = lean_unbox(v_heq_2391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27(v_f_2386_, v_g_2387_, v_numArgs_2388_, v_lhs_2389_, v_rhs_2390_, v_heq_boxed_2403_, v_a_2392_, v_a_2393_, v_a_2394_, v_a_2395_, v_a_2396_, v_a_2397_, v_a_2398_, v_a_2399_, v_a_2400_, v_a_2401_);
v_res_2404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2404_, 0, _res.v0);
}
lean_dec(v_a_2401_);
lean_dec_ref(v_a_2400_);
lean_dec(v_a_2399_);
lean_dec_ref(v_a_2398_);
lean_dec(v_a_2397_);
lean_dec_ref(v_a_2396_);
lean_dec(v_a_2395_);
lean_dec_ref(v_a_2394_);
lean_dec(v_a_2393_);
lean_dec(v_a_2392_);
return v_res_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom___boxed(lean_object* v_rhs_2405_, lean_object* v_common_2406_, lean_object* v_lhsEqCommon_x3f_2407_, lean_object* v_heq_2408_, lean_object* v_a_2409_, lean_object* v_a_2410_, lean_object* v_a_2411_, lean_object* v_a_2412_, lean_object* v_a_2413_, lean_object* v_a_2414_, lean_object* v_a_2415_, lean_object* v_a_2416_, lean_object* v_a_2417_, lean_object* v_a_2418_, lean_object* v_a_2419_){
_start:
{
uint8_t v_heq_boxed_2420_; lean_object* v_res_2421_; 
v_heq_boxed_2420_ = lean_unbox(v_heq_2408_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkProofFrom(v_rhs_2405_, v_common_2406_, v_lhsEqCommon_x3f_2407_, v_heq_boxed_2420_, v_a_2409_, v_a_2410_, v_a_2411_, v_a_2412_, v_a_2413_, v_a_2414_, v_a_2415_, v_a_2416_, v_a_2417_, v_a_2418_);
v_res_2421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2421_, 0, _res.v0);
}
lean_dec(v_a_2418_);
lean_dec_ref(v_a_2417_);
lean_dec(v_a_2416_);
lean_dec_ref(v_a_2415_);
lean_dec(v_a_2414_);
lean_dec_ref(v_a_2413_);
lean_dec(v_a_2412_);
lean_dec_ref(v_a_2411_);
lean_dec(v_a_2410_);
lean_dec(v_a_2409_);
lean_dec_ref(v_common_2406_);
return v_res_2421_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof___boxed(lean_object* v_lhs_2422_, lean_object* v_rhs_2423_, lean_object* v_heq_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
uint8_t v_heq_boxed_2436_; lean_object* v_res_2437_; 
v_heq_boxed_2436_ = lean_unbox(v_heq_2424_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof(v_lhs_2422_, v_rhs_2423_, v_heq_boxed_2436_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_);
v_res_2437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2437_, 0, _res.v0);
}
lean_dec(v_a_2434_);
lean_dec_ref(v_a_2433_);
lean_dec(v_a_2432_);
lean_dec_ref(v_a_2431_);
lean_dec(v_a_2430_);
lean_dec_ref(v_a_2429_);
lean_dec(v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec(v_a_2426_);
lean_dec(v_a_2425_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop___boxed(lean_object* v_lhs_2438_, lean_object* v_rhs_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_){
_start:
{
lean_object* v_res_2451_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrDefaultProof_loop(v_lhs_2438_, v_rhs_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_);
v_res_2451_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2451_, 0, _res.v0);
}
lean_dec(v_a_2449_);
lean_dec_ref(v_a_2448_);
lean_dec(v_a_2447_);
lean_dec_ref(v_a_2446_);
lean_dec(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec_ref(v_a_2442_);
lean_dec(v_a_2441_);
lean_dec(v_a_2440_);
lean_dec_ref(v_rhs_2439_);
lean_dec_ref(v_lhs_2438_);
return v_res_2451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore___boxed(lean_object* v_lhs_2452_, lean_object* v_rhs_2453_, lean_object* v_heq_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_, lean_object* v_a_2457_, lean_object* v_a_2458_, lean_object* v_a_2459_, lean_object* v_a_2460_, lean_object* v_a_2461_, lean_object* v_a_2462_, lean_object* v_a_2463_, lean_object* v_a_2464_, lean_object* v_a_2465_){
_start:
{
uint8_t v_heq_boxed_2466_; lean_object* v_res_2467_; 
v_heq_boxed_2466_ = lean_unbox(v_heq_2454_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_lhs_2452_, v_rhs_2453_, v_heq_boxed_2466_, v_a_2455_, v_a_2456_, v_a_2457_, v_a_2458_, v_a_2459_, v_a_2460_, v_a_2461_, v_a_2462_, v_a_2463_, v_a_2464_);
v_res_2467_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2467_, 0, _res.v0);
}
lean_dec(v_a_2464_);
lean_dec_ref(v_a_2463_);
lean_dec(v_a_2462_);
lean_dec_ref(v_a_2461_);
lean_dec(v_a_2460_);
lean_dec_ref(v_a_2459_);
lean_dec(v_a_2458_);
lean_dec_ref(v_a_2457_);
lean_dec(v_a_2456_);
lean_dec(v_a_2455_);
return v_res_2467_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqCongrProof___boxed(lean_object* v_lhs_2468_, lean_object* v_rhs_2469_, lean_object* v_a_2470_, lean_object* v_a_2471_, lean_object* v_a_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_){
_start:
{
lean_object* v_res_2481_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqCongrProof(v_lhs_2468_, v_rhs_2469_, v_a_2470_, v_a_2471_, v_a_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_);
v_res_2481_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2481_, 0, _res.v0);
}
lean_dec(v_a_2479_);
lean_dec_ref(v_a_2478_);
lean_dec(v_a_2477_);
lean_dec_ref(v_a_2476_);
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_a_2472_);
lean_dec(v_a_2471_);
lean_dec(v_a_2470_);
lean_dec_ref(v_rhs_2469_);
lean_dec_ref(v_lhs_2468_);
return v_res_2481_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqCongrSymmProof___boxed(lean_object* v_lhs_2482_, lean_object* v_rhs_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_, lean_object* v_a_2486_, lean_object* v_a_2487_, lean_object* v_a_2488_, lean_object* v_a_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_){
_start:
{
lean_object* v_res_2495_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqCongrSymmProof(v_lhs_2482_, v_rhs_2483_, v_a_2484_, v_a_2485_, v_a_2486_, v_a_2487_, v_a_2488_, v_a_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_);
v_res_2495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2495_, 0, _res.v0);
}
lean_dec(v_a_2493_);
lean_dec_ref(v_a_2492_);
lean_dec(v_a_2491_);
lean_dec_ref(v_a_2490_);
lean_dec(v_a_2489_);
lean_dec_ref(v_a_2488_);
lean_dec(v_a_2487_);
lean_dec_ref(v_a_2486_);
lean_dec(v_a_2485_);
lean_dec(v_a_2484_);
lean_dec_ref(v_rhs_2483_);
lean_dec_ref(v_lhs_2482_);
return v_res_2495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof___boxed(lean_object* v_lhs_2496_, lean_object* v_rhs_2497_, lean_object* v_heq_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_, lean_object* v_a_2501_, lean_object* v_a_2502_, lean_object* v_a_2503_, lean_object* v_a_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_){
_start:
{
uint8_t v_heq_boxed_2510_; lean_object* v_res_2511_; 
v_heq_boxed_2510_ = lean_unbox(v_heq_2498_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkCongrProof(v_lhs_2496_, v_rhs_2497_, v_heq_boxed_2510_, v_a_2499_, v_a_2500_, v_a_2501_, v_a_2502_, v_a_2503_, v_a_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_);
v_res_2511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2511_, 0, _res.v0);
}
lean_dec(v_a_2508_);
lean_dec_ref(v_a_2507_);
lean_dec(v_a_2506_);
lean_dec_ref(v_a_2505_);
lean_dec(v_a_2504_);
lean_dec_ref(v_a_2503_);
lean_dec(v_a_2502_);
lean_dec_ref(v_a_2501_);
lean_dec(v_a_2500_);
lean_dec(v_a_2499_);
return v_res_2511_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8(lean_object* v_00_u03b1_2512_, lean_object* v_ref_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___redArg(v_ref_2513_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8___boxed(lean_object* v_00_u03b1_2527_, lean_object* v_ref_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_, lean_object* v___y_2534_, lean_object* v___y_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_){
_start:
{
lean_object* v_res_2540_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_Grind_mkEqCongrSymmProof_spec__8(v_00_u03b1_2527_, v_ref_2528_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_, v___y_2535_, v___y_2536_, v___y_2537_, v___y_2538_);
v_res_2540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2540_, 0, _res.v0);
}
lean_dec(v___y_2538_);
lean_dec_ref(v___y_2537_);
lean_dec(v___y_2536_);
lean_dec_ref(v___y_2535_);
lean_dec(v___y_2534_);
lean_dec_ref(v___y_2533_);
lean_dec(v___y_2532_);
lean_dec_ref(v___y_2531_);
lean_dec(v___y_2530_);
lean_dec(v___y_2529_);
return v_res_2540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8(lean_object* v_00_u03b1_2541_, lean_object* v_name_2542_, uint8_t v_bi_2543_, lean_object* v_type_2544_, lean_object* v_k_2545_, uint8_t v_kind_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___redArg(v_name_2542_, v_bi_2543_, v_type_2544_, v_k_2545_, v_kind_2546_, v___y_2547_, v___y_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8___boxed(lean_object** _args){
lean_object* v_00_u03b1_2560_ = _args[0];
lean_object* v_name_2561_ = _args[1];
lean_object* v_bi_2562_ = _args[2];
lean_object* v_type_2563_ = _args[3];
lean_object* v_k_2564_ = _args[4];
lean_object* v_kind_2565_ = _args[5];
lean_object* v___y_2566_ = _args[6];
lean_object* v___y_2567_ = _args[7];
lean_object* v___y_2568_ = _args[8];
lean_object* v___y_2569_ = _args[9];
lean_object* v___y_2570_ = _args[10];
lean_object* v___y_2571_ = _args[11];
lean_object* v___y_2572_ = _args[12];
lean_object* v___y_2573_ = _args[13];
lean_object* v___y_2574_ = _args[14];
lean_object* v___y_2575_ = _args[15];
lean_object* v___y_2576_ = _args[16];
_start:
{
uint8_t v_bi_boxed_2577_; uint8_t v_kind_boxed_2578_; lean_object* v_res_2579_; 
v_bi_boxed_2577_ = lean_unbox(v_bi_2562_);
v_kind_boxed_2578_ = lean_unbox(v_kind_2565_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2_spec__8(v_00_u03b1_2560_, v_name_2561_, v_bi_boxed_2577_, v_type_2563_, v_k_2564_, v_kind_boxed_2578_, v___y_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_);
v_res_2579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2579_, 0, _res.v0);
}
lean_dec(v___y_2575_);
lean_dec_ref(v___y_2574_);
lean_dec(v___y_2573_);
lean_dec_ref(v___y_2572_);
lean_dec(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec_ref(v___y_2568_);
lean_dec(v___y_2567_);
lean_dec(v___y_2566_);
return v_res_2579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2(lean_object* v_00_u03b1_2580_, lean_object* v_name_2581_, lean_object* v_type_2582_, lean_object* v_k_2583_, lean_object* v___y_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_, lean_object* v___y_2590_, lean_object* v___y_2591_, lean_object* v___y_2592_, lean_object* v___y_2593_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___redArg(v_name_2581_, v_type_2582_, v_k_2583_, v___y_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_, v___y_2592_, v___y_2593_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2___boxed(lean_object* v_00_u03b1_2597_, lean_object* v_name_2598_, lean_object* v_type_2599_, lean_object* v_k_2600_, lean_object* v___y_2601_, lean_object* v___y_2602_, lean_object* v___y_2603_, lean_object* v___y_2604_, lean_object* v___y_2605_, lean_object* v___y_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_){
_start:
{
lean_object* v_res_2612_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_x27_spec__2(v_00_u03b1_2597_, v_name_2598_, v_type_2599_, v_k_2600_, v___y_2601_, v___y_2602_, v___y_2603_, v___y_2604_, v___y_2605_, v___y_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_);
v_res_2612_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2612_, 0, _res.v0);
}
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec_ref(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2603_);
lean_dec(v___y_2602_);
lean_dec(v___y_2601_);
return v_res_2612_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11(lean_object* v_00_u03b1_2613_, lean_object* v_msg_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_, lean_object* v___y_2619_, lean_object* v___y_2620_, lean_object* v___y_2621_, lean_object* v___y_2622_, lean_object* v___y_2623_, lean_object* v___y_2624_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(v_msg_2614_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___boxed(lean_object* v_00_u03b1_2628_, lean_object* v_msg_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_){
_start:
{
lean_object* v_res_2641_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11(v_00_u03b1_2628_, v_msg_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_);
v_res_2641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2641_, 0, _res.v0);
}
lean_dec(v___y_2639_);
lean_dec_ref(v___y_2638_);
lean_dec(v___y_2637_);
lean_dec_ref(v___y_2636_);
lean_dec(v___y_2635_);
lean_dec_ref(v___y_2634_);
lean_dec(v___y_2633_);
lean_dec_ref(v___y_2632_);
lean_dec(v___y_2631_);
lean_dec(v___y_2630_);
return v_res_2641_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__1(void){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2643_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqProofImpl___closed__0));
v___x_2644_ = l_Lean_stringToMessageData(v___x_2643_);
return v___x_2644_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__3(void){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2646_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqProofImpl___closed__2));
v___x_2647_ = l_Lean_stringToMessageData(v___x_2646_);
return v___x_2647_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__5(void){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2649_ = ((lean_object*)(l_Lean_Meta_Grind_mkEqProofImpl___closed__4));
v___x_2650_ = l_Lean_stringToMessageData(v___x_2649_);
return v___x_2650_;
}
}
LEAN_EXPORT lean_object* lean_grind_mk_eq_proof(lean_object* v_a_2651_, lean_object* v_b_2652_, lean_object* v_a_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_){
_start:
{
lean_object* v___y_2665_; lean_object* v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___y_2674_; lean_object* v___y_2677_; uint8_t v___y_2678_; 
lean_inc_ref(v_b_2652_);
lean_inc_ref(v_a_2651_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_a_2651_, v_b_2652_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_);
v___y_2677_ = _res.v0;
v___y_2678_ = _res.v1;
}
if (v___y_2678_ == 0)
{
uint8_t v___x_2679_; 
v___x_2679_ = lean_unbox(v___y_2677_);
lean_dec(v___y_2677_);
if (v___x_2679_ == 0)
{
lean_object* v___x_2680_; 
lean_inc_ref(v_a_2651_);
v___x_2680_ = lean_infer_type(v_a_2651_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_);
if (lean_ptr_tag(v___x_2680_) == 0)
{
lean_object* v_a_2681_; lean_object* v___x_2682_; 
v_a_2681_ = lean_ctor_get(v___x_2680_, 0);
lean_inc(v_a_2681_);
lean_dec_ref_known(v___x_2680_, 1);
lean_inc_ref(v_b_2652_);
v___x_2682_ = lean_infer_type(v_b_2652_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_);
if (lean_ptr_tag(v___x_2682_) == 0)
{
lean_object* v_a_2683_; lean_object* v___x_2685_; uint8_t v_isShared_2686_; uint8_t v_isSharedCheck_2706_; 
v_a_2683_ = lean_ctor_get(v___x_2682_, 0);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2682_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2685_ = v___x_2682_;
v_isShared_2686_ = v_isSharedCheck_2706_;
goto v_resetjp_2684_;
}
else
{
lean_inc(v_a_2683_);
lean_dec(v___x_2682_);
v___x_2685_ = lean_box(0);
v_isShared_2686_ = v_isSharedCheck_2706_;
goto v_resetjp_2684_;
}
v_resetjp_2684_:
{
lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___y_2701_; uint8_t v___y_2702_; lean_object* v___x_2704_; 
v___x_2687_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqProofImpl___closed__1, &l_Lean_Meta_Grind_mkEqProofImpl___closed__1_once, _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__1);
v___x_2688_ = l_Lean_indentExpr(v_a_2651_);
v___x_2689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2687_);
lean_ctor_set(v___x_2689_, 1, v___x_2688_);
v___x_2690_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqProofImpl___closed__3, &l_Lean_Meta_Grind_mkEqProofImpl___closed__3_once, _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__3);
v___x_2691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2689_);
lean_ctor_set(v___x_2691_, 1, v___x_2690_);
v___x_2692_ = l_Lean_indentExpr(v_a_2681_);
v___x_2693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2693_, 0, v___x_2691_);
lean_ctor_set(v___x_2693_, 1, v___x_2692_);
v___x_2694_ = lean_obj_once(&l_Lean_Meta_Grind_mkEqProofImpl___closed__5, &l_Lean_Meta_Grind_mkEqProofImpl___closed__5_once, _init_l_Lean_Meta_Grind_mkEqProofImpl___closed__5);
v___x_2695_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2695_, 0, v___x_2693_);
lean_ctor_set(v___x_2695_, 1, v___x_2694_);
v___x_2696_ = l_Lean_indentExpr(v_b_2652_);
v___x_2697_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2697_, 0, v___x_2695_);
lean_ctor_set(v___x_2697_, 1, v___x_2696_);
v___x_2698_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2698_, 0, v___x_2697_);
lean_ctor_set(v___x_2698_, 1, v___x_2690_);
v___x_2699_ = l_Lean_indentExpr(v_a_2683_);
v___x_2700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2698_);
lean_ctor_set(v___x_2700_, 1, v___x_2699_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkHCongrProof_spec__11___redArg(v___x_2700_, v_a_2659_, v_a_2660_, v_a_2661_, v_a_2662_);
v___y_2701_ = _res.v0;
v___y_2702_ = _res.v1;
}
if (v_isShared_2686_ == 0)
{
lean_ctor_set_tag(v___x_2685_, 1);
lean_ctor_set(v___x_2685_, 0, v___y_2701_);
v___x_2704_ = v___x_2685_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2705_; 
v_reuseFailAlloc_2705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2705_, 0, v___y_2701_);
v___x_2704_ = v_reuseFailAlloc_2705_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
return v___x_2704_;
}
}
}
else
{
lean_dec(v_a_2681_);
lean_dec_ref(v_b_2652_);
lean_dec_ref(v_a_2651_);
return v___x_2682_;
}
}
else
{
lean_dec_ref(v_b_2652_);
lean_dec_ref(v_a_2651_);
return v___x_2680_;
}
}
else
{
v___y_2665_ = v_a_2653_;
v___y_2666_ = v_a_2654_;
v___y_2667_ = v_a_2655_;
v___y_2668_ = v_a_2656_;
v___y_2669_ = v_a_2657_;
v___y_2670_ = v_a_2658_;
v___y_2671_ = v_a_2659_;
v___y_2672_ = v_a_2660_;
v___y_2673_ = v_a_2661_;
v___y_2674_ = v_a_2662_;
goto v___jp_2664_;
}
}
else
{
lean_object* v___x_2707_; 
lean_dec_ref(v_b_2652_);
lean_dec_ref(v_a_2651_);
v___x_2707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2707_, 0, v___y_2677_);
return v___x_2707_;
}
v___jp_2664_:
{
uint8_t v___x_2675_; lean_object* v___x_2676_; 
v___x_2675_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_a_2651_, v_b_2652_, v___x_2675_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_, v___y_2674_);
v___x_2676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2676_, 0, _res.v0);
}
return v___x_2676_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkEqProofImpl___boxed(lean_object* v_a_2708_, lean_object* v_b_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_, lean_object* v_a_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
lean_object* v_res_2721_; 
v_res_2721_ = lean_grind_mk_eq_proof(v_a_2708_, v_b_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_, v_a_2715_, v_a_2716_, v_a_2717_, v_a_2718_, v_a_2719_);
lean_dec(v_a_2719_);
lean_dec_ref(v_a_2718_);
lean_dec(v_a_2717_);
lean_dec_ref(v_a_2716_);
lean_dec(v_a_2715_);
lean_dec_ref(v_a_2714_);
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec(v_a_2710_);
return v_res_2721_;
}
}
LEAN_EXPORT lean_object* lean_grind_mk_heq_proof(lean_object* v_a_2722_, lean_object* v_b_2723_, lean_object* v_a_2724_, lean_object* v_a_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_, lean_object* v_a_2733_){
_start:
{
uint8_t v___x_2735_; lean_object* v___x_2736_; 
v___x_2735_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Proof_0__Lean_Meta_Grind_mkEqProofCore(v_a_2722_, v_b_2723_, v___x_2735_, v_a_2724_, v_a_2725_, v_a_2726_, v_a_2727_, v_a_2728_, v_a_2729_, v_a_2730_, v_a_2731_, v_a_2732_, v_a_2733_);
v___x_2736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2736_, 0, _res.v0);
}
return v___x_2736_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkHEqProofImpl___boxed(lean_object* v_a_2737_, lean_object* v_b_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_, lean_object* v_a_2746_, lean_object* v_a_2747_, lean_object* v_a_2748_, lean_object* v_a_2749_){
_start:
{
lean_object* v_res_2750_; 
v_res_2750_ = lean_grind_mk_heq_proof(v_a_2737_, v_b_2738_, v_a_2739_, v_a_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_, v_a_2745_, v_a_2746_, v_a_2747_, v_a_2748_);
lean_dec(v_a_2748_);
lean_dec_ref(v_a_2747_);
lean_dec(v_a_2746_);
lean_dec_ref(v_a_2745_);
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
lean_dec(v_a_2740_);
lean_dec(v_a_2739_);
return v_res_2750_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Proof(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Proof(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Proof(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Proof(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Proof(builtin);
}
#ifdef __cplusplus
}
#endif
