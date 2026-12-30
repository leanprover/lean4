// Lean compiler output
// Module: Lean.Meta.Sym.Canon
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.ExprPtr import Lean.Meta.SynthInstance import Lean.Meta.Sym.SynthInstance import Lean.Meta.Sym.Arith.EvalNum import Lean.Meta.IntInstTesters import Lean.Meta.NatInstTesters import Lean.Meta.LitValues import Lean.Meta.AppBuilder import Lean.Meta.Sym.Eta import Lean.Meta.WHNF import Init.Grind.Util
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_etaReduce(lean_object*);
uint8_t l_Lean_Meta_isMatcherCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_fget(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isDefEqI___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeFormer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatInt___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
struct lean_results_1 l_Lean_Meta_Structural_isInstOfNatNat___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkType;
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLitValueModulus_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isCharLit(lean_object*);
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_reduceProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_SymM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatAdd(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_reduceMatcher_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_Expr_isBoolTrue(lean_object*);
uint8_t l_Lean_Expr_isBoolFalse(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
struct lean_results_1 l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_hash___boxed(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__0_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sym"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__0_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__0_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__1_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__1_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__1_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__2_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "canon"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__2_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__2_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__0_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(230, 3, 132, 38, 134, 149, 222, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__1_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(249, 1, 190, 45, 30, 82, 81, 176)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__2_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(134, 97, 144, 214, 78, 119, 236, 177)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__4_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__4_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__4_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__5_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__4_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__5_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__5_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__7_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__5_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__7_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__7_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__9_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__7_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__9_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__9_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Sym"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__11_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__9_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(215, 84, 158, 71, 120, 158, 242, 63)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__11_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__11_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Canon"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__13_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__11_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(39, 83, 125, 6, 218, 3, 48, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__13_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__13_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__14_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__13_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(154, 171, 198, 108, 141, 151, 61, 31)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__14_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__14_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__15_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__14_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(59, 129, 34, 172, 72, 50, 70, 116)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__15_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__15_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__16_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__15_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(83, 207, 82, 133, 112, 147, 195, 77)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__16_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__16_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__17_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__16_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 103, 41, 34, 191, 138, 48, 228)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__17_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__17_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__18_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__17_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(26, 52, 130, 106, 6, 185, 228, 149)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__18_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__18_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__19_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__19_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__19_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__20_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__18_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__19_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 111, 38, 159, 202, 81, 240, 140)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__20_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__20_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__21_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__21_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__21_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__22_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__20_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__21_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(138, 83, 198, 225, 249, 91, 57, 132)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__22_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__22_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__23_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__22_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 226, 138, 193, 30, 68, 227, 228)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__23_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__23_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__24_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__23_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__8_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 70, 161, 93, 218, 182, 14, 120)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__24_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__24_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__25_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__24_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__10_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(94, 112, 163, 177, 100, 91, 121, 218)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__25_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__25_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__26_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__25_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__12_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 6, 28, 240, 79, 58, 119, 82)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__26_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__26_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__27_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__26_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1925315962) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(161, 32, 45, 47, 13, 228, 196, 13)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__27_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__27_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__28_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__28_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__28_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__29_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__27_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__28_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(34, 31, 210, 182, 50, 29, 226, 12)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__29_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__29_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__30_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__30_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__30_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__31_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__29_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__30_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(174, 160, 218, 47, 172, 76, 255, 193)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__31_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__31_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__32_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__31_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(63, 7, 146, 163, 93, 52, 225, 8)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__32_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__32_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2____boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f(lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Char"};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(18, 67, 155, 167, 151, 71, 146, 196)}};
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(27, 51, 10, 169, 25, 67, 44, 251)}};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(101, 105, 192, 171, 214, 131, 43, 105)}};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(127, 21, 77, 8, 216, 186, 116, 67)}};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ofNatLT"};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(75, 44, 243, 4, 118, 78, 150, 28)}};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8;
static lean_once_cell_t l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Canon_normNumLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult_default;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "canonType"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "canonInst"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__2_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "canonImplicit"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__4_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "visit"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__6_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(51, 81, 163, 94, 71, 156, 90, 186)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "succ"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(93, 165, 73, 246, 125, 40, 156, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMod"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMod"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__4_value),LEAN_SCALAR_PTR_LITERAL(93, 4, 3, 35, 188, 254, 191, 190)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__5_value),LEAN_SCALAR_PTR_LITERAL(120, 199, 142, 238, 9, 44, 94, 134)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HDiv"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hDiv"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__7_value),LEAN_SCALAR_PTR_LITERAL(74, 223, 78, 88, 255, 236, 144, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__8_value),LEAN_SCALAR_PTR_LITERAL(26, 183, 188, 240, 156, 118, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__10_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__11_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__14 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__14_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__13_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__14_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__17 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__16_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__17_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failed to canonicalize instance"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "\nsynthesized instance is not definitionally equal"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "\nfailed to synthesize"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nestedProof"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 140, 29, 19, 223, 104, 218, 25)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "nestedDecidable"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(65, 76, 105, 85, 179, 183, 200, 153)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Decidable"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(87, 187, 205, 215, 218, 218, 68, 60)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]: "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__5_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__7_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Canon_isSupport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_canon___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_canon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "sym canon"};
static const lean_object* l_Lean_Meta_Sym_canon___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_canon___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_79_ = 0;
v___x_80_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__32_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_78_, v___x_79_, v___x_80_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2____boxed(lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_();
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f(lean_object* v_e_90_){
_start:
{
lean_object* v_e_92_; lean_object* v___x_108_; 
v___x_108_ = l_Lean_Expr_consumeMData(v_e_90_);
lean_dec_ref(v_e_90_);
if (lean_ptr_tag(v___x_108_) == 9)
{
lean_object* v_a_109_; 
v_a_109_ = lean_ctor_get(v___x_108_, 0);
lean_inc_ref(v_a_109_);
if (lean_ptr_tag(v_a_109_) == 0)
{
lean_object* v_val_110_; lean_object* v___x_112_; uint8_t v_isShared_113_; uint8_t v_isSharedCheck_117_; 
lean_dec_ref_known(v___x_108_, 1);
v_val_110_ = lean_ctor_get(v_a_109_, 0);
v_isSharedCheck_117_ = !lean_is_exclusive(v_a_109_);
if (v_isSharedCheck_117_ == 0)
{
v___x_112_ = v_a_109_;
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
else
{
lean_inc(v_val_110_);
lean_dec(v_a_109_);
v___x_112_ = lean_box(0);
v_isShared_113_ = v_isSharedCheck_117_;
goto v_resetjp_111_;
}
v_resetjp_111_:
{
lean_object* v___x_115_; 
if (v_isShared_113_ == 0)
{
lean_ctor_set_tag(v___x_112_, 1);
v___x_115_ = v___x_112_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v_val_110_);
v___x_115_ = v_reuseFailAlloc_116_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
return v___x_115_;
}
}
}
else
{
lean_dec_ref(v_a_109_);
v_e_92_ = v___x_108_;
goto v___jp_91_;
}
}
else
{
v_e_92_ = v___x_108_;
goto v___jp_91_;
}
v___jp_91_:
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = l_Lean_Expr_cleanupAnnotations(v_e_92_);
lean_dec_ref(v_e_92_);
v___x_94_ = l_Lean_Expr_isApp(v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; 
lean_dec_ref(v___x_93_);
v___x_95_ = lean_box(0);
return v___x_95_;
}
else
{
lean_object* v___x_96_; uint8_t v___x_97_; 
v___x_96_ = l_Lean_Expr_appFnCleanup___redArg(v___x_93_);
lean_dec_ref(v___x_93_);
v___x_97_ = l_Lean_Expr_isApp(v___x_96_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; 
lean_dec_ref(v___x_96_);
v___x_98_ = lean_box(0);
return v___x_98_;
}
else
{
lean_object* v___x_99_; uint8_t v___x_100_; 
v___x_99_ = l_Lean_Expr_appFnCleanup___redArg(v___x_96_);
v___x_100_ = l_Lean_Expr_isApp(v___x_99_);
if (v___x_100_ == 0)
{
lean_object* v___x_101_; 
lean_dec_ref(v___x_99_);
lean_dec_ref(v___x_96_);
v___x_101_ = lean_box(0);
return v___x_101_;
}
else
{
lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_102_ = l_Lean_Expr_appFnCleanup___redArg(v___x_99_);
lean_dec_ref(v___x_99_);
v___x_103_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_104_ = l_Lean_Expr_isConstOf(v___x_102_, v___x_103_);
lean_dec_ref(v___x_102_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; 
lean_dec_ref(v___x_96_);
v___x_105_ = lean_box(0);
return v___x_105_;
}
else
{
lean_object* v_arg_106_; 
v_arg_106_ = lean_ctor_get(v___x_96_, 1);
lean_inc_ref(v_arg_106_);
lean_dec_ref(v___x_96_);
v_e_90_ = v_arg_106_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(lean_object* v_args_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___y_131_; uint8_t v___y_132_; lean_object* v___y_136_; uint8_t v___y_137_; lean_object* v___y_138_; lean_object* v___y_139_; lean_object* v_args_153_; uint8_t v_modified_154_; lean_object* v___y_155_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v_modified_172_; 
v___x_170_ = lean_array_get_size(v_args_124_);
v___x_171_ = lean_unsigned_to_nat(3u);
v_modified_172_ = lean_nat_dec_eq(v___x_170_, v___x_171_);
if (v_modified_172_ == 0)
{
lean_dec_ref(v_args_124_);
goto v___jp_127_;
}
else
{
uint8_t v_modified_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; uint8_t v___x_177_; 
v_modified_173_ = 0;
v___x_174_ = lean_unsigned_to_nat(1u);
v___x_175_ = lean_array_fget_borrowed(v_args_124_, v___x_174_);
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_177_ = l_Lean_Expr_isAppOf(v___x_175_, v___x_176_);
if (v___x_177_ == 0)
{
v_args_153_ = v_args_124_;
v_modified_154_ = v_modified_173_;
v___y_155_ = v_a_125_;
goto v___jp_152_;
}
else
{
lean_object* v___x_178_; 
lean_inc(v___x_175_);
v___x_178_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f(v___x_175_);
if (lean_obj_tag(v___x_178_) == 1)
{
lean_object* v_val_179_; lean_object* v___x_180_; lean_object* v_args_181_; 
v_val_179_ = lean_ctor_get(v___x_178_, 0);
lean_inc(v_val_179_);
lean_dec_ref_known(v___x_178_, 1);
v___x_180_ = l_Lean_mkRawNatLit(v_val_179_);
v_args_181_ = lean_array_fset(v_args_124_, v___x_174_, v___x_180_);
v_args_153_ = v_args_181_;
v_modified_154_ = v_modified_172_;
v___y_155_ = v_a_125_;
goto v___jp_152_;
}
else
{
lean_dec(v___x_178_);
v_args_153_ = v_args_124_;
v_modified_154_ = v_modified_173_;
v___y_155_ = v_a_125_;
goto v___jp_152_;
}
}
}
v___jp_127_:
{
lean_object* v___x_128_; uint8_t v_tag_129_; 
v___x_128_ = lean_box(0);
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
v___jp_130_:
{
if (v___y_132_ == 0)
{
lean_dec_ref(v___y_131_);
goto v___jp_127_;
}
else
{
lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_133_, 0, v___y_131_);
v_tag_134_ = 0;
struct lean_results_1 _res = {v___x_133_, v_tag_134_};
return _res;
}
}
v___jp_135_:
{
lean_object* v___y_140_; uint8_t v___y_141_; 
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatInt___redArg(v___y_136_, v___y_139_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v___x_142_; 
v___x_142_ = lean_unbox(v___y_140_);
lean_dec(v___y_140_);
if (v___x_142_ == 0)
{
v___y_131_ = v___y_138_;
v___y_132_ = v___y_137_;
goto v___jp_130_;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = lean_array_fget_borrowed(v___y_138_, v___x_143_);
v___x_145_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__1));
v___x_146_ = l_Lean_Expr_isConstOf(v___x_144_, v___x_145_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v_tag_150_; 
v___x_147_ = l_Lean_Int_mkType;
v___x_148_ = lean_array_fset(v___y_138_, v___x_143_, v___x_147_);
v___x_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
v_tag_150_ = 0;
struct lean_results_1 _res = {v___x_149_, v_tag_150_};
return _res;
}
else
{
v___y_131_ = v___y_138_;
v___y_132_ = v___y_137_;
goto v___jp_130_;
}
}
}
else
{
uint8_t v_tag_151_; 
lean_dec_ref(v___y_138_);
v_tag_151_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_151_};
return _res;
}
}
v___jp_152_:
{
lean_object* v___x_156_; lean_object* v_inst_157_; lean_object* v___y_158_; uint8_t v___y_159_; 
v___x_156_ = lean_unsigned_to_nat(2u);
v_inst_157_ = lean_array_fget_borrowed(v_args_153_, v___x_156_);
lean_inc(v_inst_157_);
{
struct lean_results_1 _res = l_Lean_Meta_Structural_isInstOfNatNat___redArg(v_inst_157_, v___y_155_);
v___y_158_ = _res.v0;
v___y_159_ = _res.v1;
}
if (v___y_159_ == 0)
{
uint8_t v___x_160_; 
v___x_160_ = lean_unbox(v___y_158_);
lean_dec(v___y_158_);
if (v___x_160_ == 0)
{
lean_inc(v_inst_157_);
v___y_136_ = v_inst_157_;
v___y_137_ = v_modified_154_;
v___y_138_ = v_args_153_;
v___y_139_ = v___y_155_;
goto v___jp_135_;
}
else
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_161_ = lean_unsigned_to_nat(0u);
v___x_162_ = lean_array_fget_borrowed(v_args_153_, v___x_161_);
v___x_163_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3));
v___x_164_ = l_Lean_Expr_isConstOf(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; uint8_t v_tag_168_; 
v___x_165_ = l_Lean_Nat_mkType;
v___x_166_ = lean_array_fset(v_args_153_, v___x_161_, v___x_165_);
v___x_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
v_tag_168_ = 0;
struct lean_results_1 _res = {v___x_167_, v_tag_168_};
return _res;
}
else
{
lean_inc(v_inst_157_);
v___y_136_ = v_inst_157_;
v___y_137_ = v_modified_154_;
v___y_138_ = v_args_153_;
v___y_139_ = v___y_155_;
goto v___jp_135_;
}
}
}
else
{
uint8_t v_tag_169_; 
lean_dec_ref(v_args_153_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_158_, v_tag_169_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___boxed(lean_object* v_args_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v_args_182_, v_a_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v_a_183_);
return v_res_185_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(lean_object* v_args_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v_args_186_, v_a_188_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___boxed(lean_object* v_args_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(v_args_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_200_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2(void){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = lean_box(0);
v___x_205_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1));
v___x_206_ = l_Lean_mkConst(v___x_205_, v___x_204_);
return v___x_206_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(lean_object* v_e_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_getBitVecValue_x3f(v_e_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
if (v___y_214_ == 0)
{
if (lean_obj_tag(v___y_213_) == 1)
{
lean_object* v_val_215_; lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_231_; 
v_val_215_ = lean_ctor_get(v___y_213_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v___y_213_);
if (v_isSharedCheck_231_ == 0)
{
v___x_217_ = v___y_213_;
v_isShared_218_ = v_isSharedCheck_231_;
goto v_resetjp_216_;
}
else
{
lean_inc(v_val_215_);
lean_dec(v___y_213_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_231_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v_fst_219_; lean_object* v_snd_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v_fst_219_ = lean_ctor_get(v_val_215_, 0);
lean_inc(v_fst_219_);
v_snd_220_ = lean_ctor_get(v_val_215_, 1);
lean_inc(v_snd_220_);
lean_dec(v_val_215_);
v___x_221_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2);
v___x_222_ = l_Lean_mkNatLit(v_fst_219_);
v___x_223_ = l_Lean_Expr_app___override(v___x_221_, v___x_222_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v___x_223_, v_snd_220_, v_a_208_, v_a_209_, v_a_210_, v_a_211_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
lean_object* v___x_227_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 0, v___y_224_);
v___x_227_ = v___x_217_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v___y_224_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
uint8_t v_tag_228_; 
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
else
{
uint8_t v_tag_230_; 
lean_del_object(v___x_217_);
v_tag_230_ = 1;
struct lean_results_1 _res = {v___y_224_, v_tag_230_};
return _res;
}
}
}
else
{
lean_object* v___x_232_; uint8_t v_tag_233_; 
lean_dec(v___y_213_);
v___x_232_ = lean_box(0);
v_tag_233_ = 0;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
}
else
{
uint8_t v_tag_234_; 
v_tag_234_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_234_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___boxed(lean_object* v_e_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_){
_start:
{
lean_object* v_res_241_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
v_res_241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_241_, 0, _res.v0);
}
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
return v_res_241_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8(void){
_start:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_259_ = lean_box(0);
v___x_260_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__7));
v___x_261_ = l_Lean_mkConst(v___x_260_, v___x_259_);
return v___x_261_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9(void){
_start:
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; 
v___x_262_ = lean_box(0);
v___x_263_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_264_ = l_Lean_mkConst(v___x_263_, v___x_262_);
return v___x_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Canon_normNumLit_x3f(lean_object* v_e_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v___y_274_; uint8_t v___y_275_; 
lean_inc_ref(v_e_265_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_265_, v_a_267_);
v___y_274_ = _res.v0;
v___y_275_ = _res.v1;
}
if (v___y_275_ == 0)
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = l_Lean_Expr_cleanupAnnotations(v___y_274_);
lean_dec(v___y_274_);
v___x_277_ = l_Lean_Expr_isApp(v___x_276_);
if (v___x_277_ == 0)
{
lean_dec_ref(v___x_276_);
lean_dec_ref(v_e_265_);
goto v___jp_271_;
}
else
{
lean_object* v_arg_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v_arg_278_ = lean_ctor_get(v___x_276_, 1);
lean_inc_ref(v_arg_278_);
v___x_279_ = l_Lean_Expr_appFnCleanup___redArg(v___x_276_);
lean_dec_ref(v___x_276_);
v___x_280_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_281_ = l_Lean_Expr_isConstOf(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
uint8_t v___x_282_; 
v___x_282_ = l_Lean_Expr_isApp(v___x_279_);
if (v___x_282_ == 0)
{
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_e_265_);
goto v___jp_271_;
}
else
{
lean_object* v_arg_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v_arg_283_ = lean_ctor_get(v___x_279_, 1);
lean_inc_ref(v_arg_283_);
v___x_284_ = l_Lean_Expr_appFnCleanup___redArg(v___x_279_);
lean_dec_ref(v___x_279_);
v___x_285_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2));
v___x_286_ = l_Lean_Expr_isConstOf(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = l_Lean_Expr_isApp(v___x_284_);
if (v___x_287_ == 0)
{
lean_dec_ref(v___x_284_);
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_e_265_);
goto v___jp_271_;
}
else
{
lean_object* v_arg_288_; lean_object* v___x_289_; lean_object* v___x_290_; uint8_t v___x_291_; 
v_arg_288_ = lean_ctor_get(v___x_284_, 1);
lean_inc_ref(v_arg_288_);
v___x_289_ = l_Lean_Expr_appFnCleanup___redArg(v___x_284_);
lean_dec_ref(v___x_284_);
v___x_290_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_291_ = l_Lean_Expr_isConstOf(v___x_289_, v___x_290_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; uint8_t v___x_293_; 
lean_dec_ref(v_arg_283_);
v___x_292_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4));
v___x_293_ = l_Lean_Expr_isConstOf(v___x_289_, v___x_292_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; uint8_t v___x_295_; 
lean_dec_ref(v_arg_288_);
lean_dec_ref(v_arg_278_);
v___x_294_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6));
v___x_295_ = l_Lean_Expr_isConstOf(v___x_289_, v___x_294_);
lean_dec_ref(v___x_289_);
if (v___x_295_ == 0)
{
lean_dec_ref(v_e_265_);
goto v___jp_271_;
}
else
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
}
}
else
{
lean_object* v___y_298_; uint8_t v___y_299_; 
lean_dec_ref(v___x_289_);
lean_dec_ref(v_e_265_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_288_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
lean_dec_ref(v_arg_288_);
if (v___y_299_ == 0)
{
if (lean_obj_tag(v___y_298_) == 1)
{
lean_object* v_val_300_; lean_object* v___y_301_; uint8_t v___y_302_; 
v_val_300_ = lean_ctor_get(v___y_298_, 0);
lean_inc(v_val_300_);
lean_dec_ref_known(v___y_298_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_278_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_301_ = _res.v0;
v___y_302_ = _res.v1;
}
lean_dec_ref(v_arg_278_);
if (v___y_302_ == 0)
{
if (lean_obj_tag(v___y_301_) == 1)
{
lean_object* v_val_303_; lean_object* v___x_305_; uint8_t v_isShared_306_; uint8_t v_isSharedCheck_322_; 
v_val_303_ = lean_ctor_get(v___y_301_, 0);
v_isSharedCheck_322_ = !lean_is_exclusive(v___y_301_);
if (v_isSharedCheck_322_ == 0)
{
v___x_305_ = v___y_301_;
v_isShared_306_ = v_isSharedCheck_322_;
goto v_resetjp_304_;
}
else
{
lean_inc(v_val_303_);
lean_dec(v___y_301_);
v___x_305_ = lean_box(0);
v_isShared_306_ = v_isSharedCheck_322_;
goto v_resetjp_304_;
}
v_resetjp_304_:
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = lean_nat_dec_eq(v_val_300_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___y_313_; uint8_t v___y_314_; 
v___x_309_ = lean_obj_once(&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8, &l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8_once, _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8);
lean_inc(v_val_300_);
v___x_310_ = l_Lean_mkNatLit(v_val_300_);
v___x_311_ = l_Lean_Expr_app___override(v___x_309_, v___x_310_);
v___x_312_ = lean_nat_mod(v_val_303_, v_val_300_);
lean_dec(v_val_300_);
lean_dec(v_val_303_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v___x_311_, v___x_312_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
lean_object* v___x_316_; 
if (v_isShared_306_ == 0)
{
lean_ctor_set(v___x_305_, 0, v___y_313_);
v___x_316_ = v___x_305_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___y_313_);
v___x_316_ = v_reuseFailAlloc_318_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
uint8_t v_tag_317_; 
v_tag_317_ = 0;
struct lean_results_1 _res = {v___x_316_, v_tag_317_};
return _res;
}
}
else
{
uint8_t v_tag_319_; 
lean_del_object(v___x_305_);
v_tag_319_ = 1;
struct lean_results_1 _res = {v___y_313_, v_tag_319_};
return _res;
}
}
else
{
lean_object* v___x_320_; uint8_t v_tag_321_; 
lean_del_object(v___x_305_);
lean_dec(v_val_303_);
lean_dec(v_val_300_);
v___x_320_ = lean_box(0);
v_tag_321_ = 0;
struct lean_results_1 _res = {v___x_320_, v_tag_321_};
return _res;
}
}
}
else
{
lean_object* v___x_323_; uint8_t v_tag_324_; 
lean_dec(v___y_301_);
lean_dec(v_val_300_);
v___x_323_ = lean_box(0);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
}
else
{
uint8_t v_tag_325_; 
lean_dec(v_val_300_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___y_301_, v_tag_325_};
return _res;
}
}
else
{
lean_object* v___x_326_; uint8_t v_tag_327_; 
lean_dec(v___y_298_);
lean_dec_ref(v_arg_278_);
v___x_326_ = lean_box(0);
v_tag_327_ = 0;
struct lean_results_1 _res = {v___x_326_, v_tag_327_};
return _res;
}
}
else
{
uint8_t v_tag_328_; 
lean_dec_ref(v_arg_278_);
v_tag_328_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_328_};
return _res;
}
}
}
else
{
lean_object* v___y_329_; uint8_t v___y_330_; 
lean_dec_ref(v___x_289_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_e_265_);
lean_inc_ref(v_arg_288_);
{
struct lean_results_1 _res = l_Lean_Meta_getLitValueModulus_x3f(v_arg_288_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_329_ = _res.v0;
v___y_330_ = _res.v1;
}
if (v___y_330_ == 0)
{
if (lean_obj_tag(v___y_329_) == 1)
{
lean_object* v_val_331_; lean_object* v___y_332_; uint8_t v___y_333_; 
v_val_331_ = lean_ctor_get(v___y_329_, 0);
lean_inc(v_val_331_);
lean_dec_ref_known(v___y_329_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_283_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
lean_dec_ref(v_arg_283_);
if (v___y_333_ == 0)
{
if (lean_obj_tag(v___y_332_) == 1)
{
lean_object* v_val_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_352_; 
v_val_337_ = lean_ctor_get(v___y_332_, 0);
v_isSharedCheck_352_ = !lean_is_exclusive(v___y_332_);
if (v_isSharedCheck_352_ == 0)
{
v___x_339_ = v___y_332_;
v_isShared_340_ = v_isSharedCheck_352_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_val_337_);
lean_dec(v___y_332_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_352_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_nat_dec_eq(v_val_331_, v___x_341_);
if (v___x_342_ == 0)
{
uint8_t v___x_343_; 
v___x_343_ = lean_nat_dec_lt(v_val_337_, v_val_331_);
if (v___x_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_344_ = lean_nat_mod(v_val_337_, v_val_331_);
lean_dec(v_val_331_);
lean_dec(v_val_337_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v_arg_288_, v___x_344_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___x_348_; 
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 0, v___y_345_);
v___x_348_ = v___x_339_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___y_345_);
v___x_348_ = v_reuseFailAlloc_350_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
uint8_t v_tag_349_; 
v_tag_349_ = 0;
struct lean_results_1 _res = {v___x_348_, v_tag_349_};
return _res;
}
}
else
{
uint8_t v_tag_351_; 
lean_del_object(v___x_339_);
v_tag_351_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_351_};
return _res;
}
}
else
{
lean_del_object(v___x_339_);
lean_dec(v_val_337_);
lean_dec(v_val_331_);
lean_dec_ref(v_arg_288_);
goto v___jp_334_;
}
}
else
{
lean_del_object(v___x_339_);
lean_dec(v_val_337_);
lean_dec(v_val_331_);
lean_dec_ref(v_arg_288_);
goto v___jp_334_;
}
}
}
else
{
lean_object* v___x_353_; uint8_t v_tag_354_; 
lean_dec(v___y_332_);
lean_dec(v_val_331_);
lean_dec_ref(v_arg_288_);
v___x_353_ = lean_box(0);
v_tag_354_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_354_};
return _res;
}
v___jp_334_:
{
lean_object* v___x_335_; uint8_t v_tag_336_; 
v___x_335_ = lean_box(0);
v_tag_336_ = 0;
struct lean_results_1 _res = {v___x_335_, v_tag_336_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
lean_dec(v_val_331_);
lean_dec_ref(v_arg_288_);
v_tag_355_ = 1;
struct lean_results_1 _res = {v___y_332_, v_tag_355_};
return _res;
}
}
else
{
lean_object* v___x_356_; uint8_t v_tag_357_; 
lean_dec(v___y_329_);
lean_dec_ref(v_arg_288_);
lean_dec_ref(v_arg_283_);
v___x_356_ = lean_box(0);
v_tag_357_ = 0;
struct lean_results_1 _res = {v___x_356_, v_tag_357_};
return _res;
}
}
else
{
uint8_t v_tag_358_; 
lean_dec_ref(v_arg_288_);
lean_dec_ref(v_arg_283_);
v_tag_358_ = 1;
struct lean_results_1 _res = {v___y_329_, v_tag_358_};
return _res;
}
}
}
}
else
{
lean_object* v___y_359_; uint8_t v___y_360_; 
lean_dec_ref(v___x_284_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_265_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
if (v___y_360_ == 0)
{
if (lean_obj_tag(v___y_359_) == 1)
{
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
else
{
lean_object* v___y_361_; uint8_t v___y_362_; 
lean_dec(v___y_359_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_278_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
lean_dec_ref(v_arg_278_);
if (v___y_362_ == 0)
{
if (lean_obj_tag(v___y_361_) == 1)
{
lean_object* v_val_363_; lean_object* v___x_365_; uint8_t v_isShared_366_; uint8_t v_isSharedCheck_376_; 
v_val_363_ = lean_ctor_get(v___y_361_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___y_361_);
if (v_isSharedCheck_376_ == 0)
{
v___x_365_ = v___y_361_;
v_isShared_366_ = v_isSharedCheck_376_;
goto v_resetjp_364_;
}
else
{
lean_inc(v_val_363_);
lean_dec(v___y_361_);
v___x_365_ = lean_box(0);
v_isShared_366_ = v_isSharedCheck_376_;
goto v_resetjp_364_;
}
v_resetjp_364_:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___y_369_; uint8_t v___y_370_; 
v___x_367_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2);
v___x_368_ = l_Lean_Expr_app___override(v___x_367_, v_arg_283_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v___x_368_, v_val_363_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
lean_object* v___x_372_; 
if (v_isShared_366_ == 0)
{
lean_ctor_set(v___x_365_, 0, v___y_369_);
v___x_372_ = v___x_365_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v___y_369_);
v___x_372_ = v_reuseFailAlloc_374_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
uint8_t v_tag_373_; 
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
else
{
uint8_t v_tag_375_; 
lean_del_object(v___x_365_);
v_tag_375_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_375_};
return _res;
}
}
}
else
{
lean_object* v___x_377_; uint8_t v_tag_378_; 
lean_dec(v___y_361_);
lean_dec_ref(v_arg_283_);
v___x_377_ = lean_box(0);
v_tag_378_ = 0;
struct lean_results_1 _res = {v___x_377_, v_tag_378_};
return _res;
}
}
else
{
uint8_t v_tag_379_; 
lean_dec_ref(v_arg_283_);
v_tag_379_ = 1;
struct lean_results_1 _res = {v___y_361_, v_tag_379_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
}
}
}
else
{
uint8_t v___x_380_; 
lean_dec_ref(v___x_279_);
v___x_380_ = l_Lean_Expr_isCharLit(v_e_265_);
lean_dec_ref(v_e_265_);
if (v___x_380_ == 0)
{
lean_object* v___y_381_; uint8_t v___y_382_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_278_, v_a_266_, v_a_267_, v_a_268_, v_a_269_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
lean_dec_ref(v_arg_278_);
if (v___y_382_ == 0)
{
if (lean_obj_tag(v___y_381_) == 1)
{
lean_object* v_val_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_396_; 
v_val_383_ = lean_ctor_get(v___y_381_, 0);
v_isSharedCheck_396_ = !lean_is_exclusive(v___y_381_);
if (v_isSharedCheck_396_ == 0)
{
v___x_385_ = v___y_381_;
v_isShared_386_ = v_isSharedCheck_396_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_val_383_);
lean_dec(v___y_381_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_396_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
uint32_t v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_393_; 
v___x_387_ = l_Char_ofNat(v_val_383_);
lean_dec(v_val_383_);
v___x_388_ = lean_obj_once(&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9, &l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9_once, _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9);
v___x_389_ = lean_uint32_to_nat(v___x_387_);
v___x_390_ = l_Lean_mkRawNatLit(v___x_389_);
v___x_391_ = l_Lean_Expr_app___override(v___x_388_, v___x_390_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 0, v___x_391_);
v___x_393_ = v___x_385_;
goto v_reusejp_392_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_391_);
v___x_393_ = v_reuseFailAlloc_395_;
goto v_reusejp_392_;
}
v_reusejp_392_:
{
uint8_t v_tag_394_; 
v_tag_394_ = 0;
struct lean_results_1 _res = {v___x_393_, v_tag_394_};
return _res;
}
}
}
else
{
lean_object* v___x_397_; uint8_t v_tag_398_; 
lean_dec(v___y_381_);
v___x_397_ = lean_box(0);
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
}
else
{
uint8_t v_tag_399_; 
v_tag_399_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_399_};
return _res;
}
}
else
{
lean_object* v___x_400_; uint8_t v_tag_401_; 
lean_dec_ref(v_arg_278_);
v___x_400_ = lean_box(0);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_402_; 
lean_dec_ref(v_e_265_);
v_tag_402_ = 1;
struct lean_results_1 _res = {v___y_274_, v_tag_402_};
return _res;
}
v___jp_271_:
{
lean_object* v___x_272_; uint8_t v_tag_273_; 
v___x_272_ = lean_box(0);
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___boxed(lean_object* v_e_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_e_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_);
v_res_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_409_, 0, _res.v0);
}
lean_dec(v_a_407_);
lean_dec_ref(v_a_406_);
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
return v_res_409_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(lean_object* v_e_412_, lean_object* v_k_413_, uint8_t v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_422_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0));
v___x_423_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1));
if (v_a_414_ == 0)
{
lean_object* v___x_424_; lean_object* v_canon_425_; lean_object* v_cache_426_; lean_object* v___x_427_; 
v___x_424_ = lean_st_ref_get(v_a_416_);
v_canon_425_ = lean_ctor_get(v___x_424_, 11);
lean_inc_ref(v_canon_425_);
lean_dec(v___x_424_);
v_cache_426_ = lean_ctor_get(v_canon_425_, 0);
lean_inc_ref(v_cache_426_);
lean_dec_ref(v_canon_425_);
lean_inc_ref(v_e_412_);
v___x_427_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_422_, v___x_423_, v_cache_426_, v_e_412_);
lean_dec_ref(v_cache_426_);
if (lean_obj_tag(v___x_427_) == 1)
{
lean_object* v_val_428_; uint8_t v_tag_429_; 
lean_dec_ref(v_k_413_);
lean_dec_ref(v_e_412_);
v_val_428_ = lean_ctor_get(v___x_427_, 0);
lean_inc(v_val_428_);
lean_dec_ref_known(v___x_427_, 1);
v_tag_429_ = 0;
struct lean_results_1 _res = {v_val_428_, v_tag_429_};
return _res;
}
else
{
lean_object* v___x_430_; lean_object* v___x_431_; 
lean_dec(v___x_427_);
v___x_430_ = lean_box(v_a_414_);
lean_inc(v_a_420_);
lean_inc_ref(v_a_419_);
lean_inc(v_a_418_);
lean_inc_ref(v_a_417_);
lean_inc(v_a_416_);
lean_inc_ref(v_a_415_);
v___x_431_ = lean_apply_8(v_k_413_, v___x_430_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, lean_box(0));
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v_a_432_; lean_object* v___x_433_; lean_object* v_canon_434_; lean_object* v_share_435_; lean_object* v_maxFVar_436_; lean_object* v_proofInstInfo_437_; lean_object* v_proofInstInfoFVar_438_; lean_object* v_letValue_439_; lean_object* v_inferType_440_; lean_object* v_getLevel_441_; lean_object* v_congrInfo_442_; lean_object* v_defEqI_443_; lean_object* v_extensions_444_; lean_object* v_issues_445_; lean_object* v_instanceOverrides_446_; uint8_t v_debug_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_466_; 
v_a_432_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_431_, 1);
v___x_433_ = lean_st_ref_take(v_a_416_);
v_canon_434_ = lean_ctor_get(v___x_433_, 11);
v_share_435_ = lean_ctor_get(v___x_433_, 0);
v_maxFVar_436_ = lean_ctor_get(v___x_433_, 1);
v_proofInstInfo_437_ = lean_ctor_get(v___x_433_, 2);
v_proofInstInfoFVar_438_ = lean_ctor_get(v___x_433_, 3);
v_letValue_439_ = lean_ctor_get(v___x_433_, 4);
v_inferType_440_ = lean_ctor_get(v___x_433_, 5);
v_getLevel_441_ = lean_ctor_get(v___x_433_, 6);
v_congrInfo_442_ = lean_ctor_get(v___x_433_, 7);
v_defEqI_443_ = lean_ctor_get(v___x_433_, 8);
v_extensions_444_ = lean_ctor_get(v___x_433_, 9);
v_issues_445_ = lean_ctor_get(v___x_433_, 10);
v_instanceOverrides_446_ = lean_ctor_get(v___x_433_, 12);
v_debug_447_ = lean_ctor_get_uint8(v___x_433_, sizeof(void*)*13);
v_isSharedCheck_466_ = !lean_is_exclusive(v___x_433_);
if (v_isSharedCheck_466_ == 0)
{
v___x_449_ = v___x_433_;
v_isShared_450_ = v_isSharedCheck_466_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_instanceOverrides_446_);
lean_inc(v_canon_434_);
lean_inc(v_issues_445_);
lean_inc(v_extensions_444_);
lean_inc(v_defEqI_443_);
lean_inc(v_congrInfo_442_);
lean_inc(v_getLevel_441_);
lean_inc(v_inferType_440_);
lean_inc(v_letValue_439_);
lean_inc(v_proofInstInfoFVar_438_);
lean_inc(v_proofInstInfo_437_);
lean_inc(v_maxFVar_436_);
lean_inc(v_share_435_);
lean_dec(v___x_433_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_466_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v_cache_451_; lean_object* v_cacheInType_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_465_; 
v_cache_451_ = lean_ctor_get(v_canon_434_, 0);
v_cacheInType_452_ = lean_ctor_get(v_canon_434_, 1);
v_isSharedCheck_465_ = !lean_is_exclusive(v_canon_434_);
if (v_isSharedCheck_465_ == 0)
{
v___x_454_ = v_canon_434_;
v_isShared_455_ = v_isSharedCheck_465_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_cacheInType_452_);
lean_inc(v_cache_451_);
lean_dec(v_canon_434_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_465_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v___x_456_; lean_object* v___x_458_; 
lean_inc(v_a_432_);
v___x_456_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_422_, v___x_423_, v_cache_451_, v_e_412_, v_a_432_);
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 0, v___x_456_);
v___x_458_ = v___x_454_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_456_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_cacheInType_452_);
v___x_458_ = v_reuseFailAlloc_464_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 11, v___x_458_);
v___x_460_ = v___x_449_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_share_435_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_maxFVar_436_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v_proofInstInfo_437_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v_proofInstInfoFVar_438_);
lean_ctor_set(v_reuseFailAlloc_463_, 4, v_letValue_439_);
lean_ctor_set(v_reuseFailAlloc_463_, 5, v_inferType_440_);
lean_ctor_set(v_reuseFailAlloc_463_, 6, v_getLevel_441_);
lean_ctor_set(v_reuseFailAlloc_463_, 7, v_congrInfo_442_);
lean_ctor_set(v_reuseFailAlloc_463_, 8, v_defEqI_443_);
lean_ctor_set(v_reuseFailAlloc_463_, 9, v_extensions_444_);
lean_ctor_set(v_reuseFailAlloc_463_, 10, v_issues_445_);
lean_ctor_set(v_reuseFailAlloc_463_, 11, v___x_458_);
lean_ctor_set(v_reuseFailAlloc_463_, 12, v_instanceOverrides_446_);
lean_ctor_set_uint8(v_reuseFailAlloc_463_, sizeof(void*)*13, v_debug_447_);
v___x_460_ = v_reuseFailAlloc_463_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
lean_object* v___x_461_; uint8_t v_tag_462_; 
v___x_461_ = lean_st_ref_put(v_a_416_, v___x_460_);
v_tag_462_ = 0;
struct lean_results_1 _res = {v_a_432_, v_tag_462_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_412_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_431_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_431_);
lean_dec_ref(v___x_431_);
return _res;
}
}
}
else
{
lean_object* v___x_467_; lean_object* v_canon_468_; lean_object* v_cacheInType_469_; lean_object* v___x_470_; 
v___x_467_ = lean_st_ref_get(v_a_416_);
v_canon_468_ = lean_ctor_get(v___x_467_, 11);
lean_inc_ref(v_canon_468_);
lean_dec(v___x_467_);
v_cacheInType_469_ = lean_ctor_get(v_canon_468_, 1);
lean_inc_ref(v_cacheInType_469_);
lean_dec_ref(v_canon_468_);
lean_inc_ref(v_e_412_);
v___x_470_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_422_, v___x_423_, v_cacheInType_469_, v_e_412_);
lean_dec_ref(v_cacheInType_469_);
if (lean_obj_tag(v___x_470_) == 1)
{
lean_object* v_val_471_; uint8_t v_tag_472_; 
lean_dec_ref(v_k_413_);
lean_dec_ref(v_e_412_);
v_val_471_ = lean_ctor_get(v___x_470_, 0);
lean_inc(v_val_471_);
lean_dec_ref_known(v___x_470_, 1);
v_tag_472_ = 0;
struct lean_results_1 _res = {v_val_471_, v_tag_472_};
return _res;
}
else
{
lean_object* v___x_473_; lean_object* v___x_474_; 
lean_dec(v___x_470_);
v___x_473_ = lean_box(v_a_414_);
lean_inc(v_a_420_);
lean_inc_ref(v_a_419_);
lean_inc(v_a_418_);
lean_inc_ref(v_a_417_);
lean_inc(v_a_416_);
lean_inc_ref(v_a_415_);
v___x_474_ = lean_apply_8(v_k_413_, v___x_473_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, lean_box(0));
if (lean_ptr_tag(v___x_474_) == 0)
{
lean_object* v_a_475_; lean_object* v___x_476_; lean_object* v_canon_477_; lean_object* v_share_478_; lean_object* v_maxFVar_479_; lean_object* v_proofInstInfo_480_; lean_object* v_proofInstInfoFVar_481_; lean_object* v_letValue_482_; lean_object* v_inferType_483_; lean_object* v_getLevel_484_; lean_object* v_congrInfo_485_; lean_object* v_defEqI_486_; lean_object* v_extensions_487_; lean_object* v_issues_488_; lean_object* v_instanceOverrides_489_; uint8_t v_debug_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_509_; 
v_a_475_ = lean_ctor_get(v___x_474_, 0);
lean_inc(v_a_475_);
lean_dec_ref_known(v___x_474_, 1);
v___x_476_ = lean_st_ref_take(v_a_416_);
v_canon_477_ = lean_ctor_get(v___x_476_, 11);
v_share_478_ = lean_ctor_get(v___x_476_, 0);
v_maxFVar_479_ = lean_ctor_get(v___x_476_, 1);
v_proofInstInfo_480_ = lean_ctor_get(v___x_476_, 2);
v_proofInstInfoFVar_481_ = lean_ctor_get(v___x_476_, 3);
v_letValue_482_ = lean_ctor_get(v___x_476_, 4);
v_inferType_483_ = lean_ctor_get(v___x_476_, 5);
v_getLevel_484_ = lean_ctor_get(v___x_476_, 6);
v_congrInfo_485_ = lean_ctor_get(v___x_476_, 7);
v_defEqI_486_ = lean_ctor_get(v___x_476_, 8);
v_extensions_487_ = lean_ctor_get(v___x_476_, 9);
v_issues_488_ = lean_ctor_get(v___x_476_, 10);
v_instanceOverrides_489_ = lean_ctor_get(v___x_476_, 12);
v_debug_490_ = lean_ctor_get_uint8(v___x_476_, sizeof(void*)*13);
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_476_);
if (v_isSharedCheck_509_ == 0)
{
v___x_492_ = v___x_476_;
v_isShared_493_ = v_isSharedCheck_509_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_instanceOverrides_489_);
lean_inc(v_canon_477_);
lean_inc(v_issues_488_);
lean_inc(v_extensions_487_);
lean_inc(v_defEqI_486_);
lean_inc(v_congrInfo_485_);
lean_inc(v_getLevel_484_);
lean_inc(v_inferType_483_);
lean_inc(v_letValue_482_);
lean_inc(v_proofInstInfoFVar_481_);
lean_inc(v_proofInstInfo_480_);
lean_inc(v_maxFVar_479_);
lean_inc(v_share_478_);
lean_dec(v___x_476_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_509_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v_cache_494_; lean_object* v_cacheInType_495_; lean_object* v___x_497_; uint8_t v_isShared_498_; uint8_t v_isSharedCheck_508_; 
v_cache_494_ = lean_ctor_get(v_canon_477_, 0);
v_cacheInType_495_ = lean_ctor_get(v_canon_477_, 1);
v_isSharedCheck_508_ = !lean_is_exclusive(v_canon_477_);
if (v_isSharedCheck_508_ == 0)
{
v___x_497_ = v_canon_477_;
v_isShared_498_ = v_isSharedCheck_508_;
goto v_resetjp_496_;
}
else
{
lean_inc(v_cacheInType_495_);
lean_inc(v_cache_494_);
lean_dec(v_canon_477_);
v___x_497_ = lean_box(0);
v_isShared_498_ = v_isSharedCheck_508_;
goto v_resetjp_496_;
}
v_resetjp_496_:
{
lean_object* v___x_499_; lean_object* v___x_501_; 
lean_inc(v_a_475_);
v___x_499_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_422_, v___x_423_, v_cacheInType_495_, v_e_412_, v_a_475_);
if (v_isShared_498_ == 0)
{
lean_ctor_set(v___x_497_, 1, v___x_499_);
v___x_501_ = v___x_497_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_cache_494_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v___x_499_);
v___x_501_ = v_reuseFailAlloc_507_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
lean_object* v___x_503_; 
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 11, v___x_501_);
v___x_503_ = v___x_492_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_share_478_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_maxFVar_479_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v_proofInstInfo_480_);
lean_ctor_set(v_reuseFailAlloc_506_, 3, v_proofInstInfoFVar_481_);
lean_ctor_set(v_reuseFailAlloc_506_, 4, v_letValue_482_);
lean_ctor_set(v_reuseFailAlloc_506_, 5, v_inferType_483_);
lean_ctor_set(v_reuseFailAlloc_506_, 6, v_getLevel_484_);
lean_ctor_set(v_reuseFailAlloc_506_, 7, v_congrInfo_485_);
lean_ctor_set(v_reuseFailAlloc_506_, 8, v_defEqI_486_);
lean_ctor_set(v_reuseFailAlloc_506_, 9, v_extensions_487_);
lean_ctor_set(v_reuseFailAlloc_506_, 10, v_issues_488_);
lean_ctor_set(v_reuseFailAlloc_506_, 11, v___x_501_);
lean_ctor_set(v_reuseFailAlloc_506_, 12, v_instanceOverrides_489_);
lean_ctor_set_uint8(v_reuseFailAlloc_506_, sizeof(void*)*13, v_debug_490_);
v___x_503_ = v_reuseFailAlloc_506_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; uint8_t v_tag_505_; 
v___x_504_ = lean_st_ref_put(v_a_416_, v___x_503_);
v_tag_505_ = 0;
struct lean_results_1 _res = {v_a_475_, v_tag_505_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_412_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_474_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_474_);
lean_dec_ref(v___x_474_);
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___boxed(lean_object* v_e_510_, lean_object* v_k_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_){
_start:
{
uint8_t v_a_boxed_520_; lean_object* v_res_521_; 
v_a_boxed_520_ = lean_unbox(v_a_512_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(v_e_510_, v_k_511_, v_a_boxed_520_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_);
v_res_521_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_521_, 0, _res.v0);
}
lean_dec(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
lean_dec(v_a_514_);
lean_dec_ref(v_a_513_);
return v_res_521_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(lean_object* v_e_528_){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_529_ = l_Lean_Expr_cleanupAnnotations(v_e_528_);
v___x_530_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__1));
v___x_531_ = l_Lean_Expr_isConstOf(v___x_529_, v___x_530_);
if (v___x_531_ == 0)
{
uint8_t v___x_532_; 
v___x_532_ = l_Lean_Expr_isApp(v___x_529_);
if (v___x_532_ == 0)
{
lean_dec_ref(v___x_529_);
return v___x_532_;
}
else
{
lean_object* v___x_533_; uint8_t v___x_534_; 
v___x_533_ = l_Lean_Expr_appFnCleanup___redArg(v___x_529_);
v___x_534_ = l_Lean_Expr_isApp(v___x_533_);
if (v___x_534_ == 0)
{
lean_dec_ref(v___x_533_);
lean_dec_ref(v___x_529_);
return v___x_534_;
}
else
{
lean_object* v___x_535_; uint8_t v___x_536_; 
v___x_535_ = l_Lean_Expr_appFnCleanup___redArg(v___x_533_);
v___x_536_ = l_Lean_Expr_isApp(v___x_535_);
if (v___x_536_ == 0)
{
lean_dec_ref(v___x_535_);
lean_dec_ref(v___x_533_);
lean_dec_ref(v___x_529_);
return v___x_536_;
}
else
{
lean_object* v___x_537_; lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_537_ = l_Lean_Expr_appFnCleanup___redArg(v___x_535_);
lean_dec_ref(v___x_535_);
v___x_538_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3));
v___x_539_ = l_Lean_Expr_isConstOf(v___x_537_, v___x_538_);
lean_dec_ref(v___x_537_);
if (v___x_539_ == 0)
{
lean_dec_ref(v___x_533_);
lean_dec_ref(v___x_529_);
return v___x_539_;
}
else
{
lean_object* v_arg_540_; uint8_t v___x_541_; 
v_arg_540_ = lean_ctor_get(v___x_533_, 1);
lean_inc_ref(v_arg_540_);
lean_dec_ref(v___x_533_);
v___x_541_ = l_Lean_Expr_isBoolTrue(v_arg_540_);
lean_dec_ref(v_arg_540_);
if (v___x_541_ == 0)
{
lean_dec_ref(v___x_529_);
return v___x_541_;
}
else
{
lean_object* v_arg_542_; uint8_t v___x_543_; 
v_arg_542_ = lean_ctor_get(v___x_529_, 1);
lean_inc_ref(v_arg_542_);
lean_dec_ref(v___x_529_);
v___x_543_ = l_Lean_Expr_isBoolTrue(v_arg_542_);
lean_dec_ref(v_arg_542_);
return v___x_543_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_529_);
return v___x_531_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___boxed(lean_object* v_e_544_){
_start:
{
uint8_t v_res_545_; lean_object* v_r_546_; 
v_res_545_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(v_e_544_);
lean_dec_ref(v_e_544_);
v_r_546_ = lean_box(v_res_545_);
return v_r_546_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(lean_object* v_e_550_){
_start:
{
lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_551_ = l_Lean_Expr_cleanupAnnotations(v_e_550_);
v___x_552_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__1));
v___x_553_ = l_Lean_Expr_isConstOf(v___x_551_, v___x_552_);
if (v___x_553_ == 0)
{
uint8_t v___x_554_; 
v___x_554_ = l_Lean_Expr_isApp(v___x_551_);
if (v___x_554_ == 0)
{
lean_dec_ref(v___x_551_);
return v___x_554_;
}
else
{
lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_555_ = l_Lean_Expr_appFnCleanup___redArg(v___x_551_);
v___x_556_ = l_Lean_Expr_isApp(v___x_555_);
if (v___x_556_ == 0)
{
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_551_);
return v___x_556_;
}
else
{
lean_object* v___x_557_; uint8_t v___x_558_; 
v___x_557_ = l_Lean_Expr_appFnCleanup___redArg(v___x_555_);
v___x_558_ = l_Lean_Expr_isApp(v___x_557_);
if (v___x_558_ == 0)
{
lean_dec_ref(v___x_557_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_551_);
return v___x_558_;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v___x_559_ = l_Lean_Expr_appFnCleanup___redArg(v___x_557_);
lean_dec_ref(v___x_557_);
v___x_560_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3));
v___x_561_ = l_Lean_Expr_isConstOf(v___x_559_, v___x_560_);
lean_dec_ref(v___x_559_);
if (v___x_561_ == 0)
{
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_551_);
return v___x_561_;
}
else
{
lean_object* v_arg_562_; uint8_t v___x_563_; 
v_arg_562_ = lean_ctor_get(v___x_555_, 1);
lean_inc_ref(v_arg_562_);
lean_dec_ref(v___x_555_);
v___x_563_ = l_Lean_Expr_isBoolFalse(v_arg_562_);
lean_dec_ref(v_arg_562_);
if (v___x_563_ == 0)
{
lean_dec_ref(v___x_551_);
return v___x_563_;
}
else
{
lean_object* v_arg_564_; uint8_t v___x_565_; 
v_arg_564_ = lean_ctor_get(v___x_551_, 1);
lean_inc_ref(v_arg_564_);
lean_dec_ref(v___x_551_);
v___x_565_ = l_Lean_Expr_isBoolTrue(v_arg_564_);
lean_dec_ref(v_arg_564_);
return v___x_565_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_551_);
return v___x_553_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___boxed(lean_object* v_e_566_){
_start:
{
uint8_t v_res_567_; lean_object* v_r_568_; 
v_res_567_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(v_e_566_);
lean_dec_ref(v_e_566_);
v_r_568_ = lean_box(v_res_567_);
return v_r_568_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl(uint8_t v_x_569_){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = lean_box(v_x_569_);
v___x_571_ = lean_obj_tag_nat(v___x_570_);
lean_dec(v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl___boxed(lean_object* v_x_572_){
_start:
{
uint8_t v_x_4__boxed_573_; lean_object* v_res_574_; 
v_x_4__boxed_573_ = lean_unbox(v_x_572_);
v_res_574_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl(v_x_4__boxed_573_);
return v_res_574_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg(lean_object* v_k_575_){
_start:
{
lean_inc(v_k_575_);
return v_k_575_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg___boxed(lean_object* v_k_576_){
_start:
{
lean_object* v_res_577_; 
v_res_577_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg(v_k_576_);
lean_dec(v_k_576_);
return v_res_577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim(lean_object* v_motive_578_, lean_object* v_ctorIdx_579_, uint8_t v_t_580_, lean_object* v_h_581_, lean_object* v_k_582_){
_start:
{
lean_inc(v_k_582_);
return v_k_582_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___boxed(lean_object* v_motive_583_, lean_object* v_ctorIdx_584_, lean_object* v_t_585_, lean_object* v_h_586_, lean_object* v_k_587_){
_start:
{
uint8_t v_t_boxed_588_; lean_object* v_res_589_; 
v_t_boxed_588_ = lean_unbox(v_t_585_);
v_res_589_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim(v_motive_583_, v_ctorIdx_584_, v_t_boxed_588_, v_h_586_, v_k_587_);
lean_dec(v_k_587_);
lean_dec(v_ctorIdx_584_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg(lean_object* v_canonType_590_){
_start:
{
lean_inc(v_canonType_590_);
return v_canonType_590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg___boxed(lean_object* v_canonType_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg(v_canonType_591_);
lean_dec(v_canonType_591_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim(lean_object* v_motive_593_, uint8_t v_t_594_, lean_object* v_h_595_, lean_object* v_canonType_596_){
_start:
{
lean_inc(v_canonType_596_);
return v_canonType_596_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___boxed(lean_object* v_motive_597_, lean_object* v_t_598_, lean_object* v_h_599_, lean_object* v_canonType_600_){
_start:
{
uint8_t v_t_boxed_601_; lean_object* v_res_602_; 
v_t_boxed_601_ = lean_unbox(v_t_598_);
v_res_602_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim(v_motive_597_, v_t_boxed_601_, v_h_599_, v_canonType_600_);
lean_dec(v_canonType_600_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg(lean_object* v_canonInst_603_){
_start:
{
lean_inc(v_canonInst_603_);
return v_canonInst_603_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg___boxed(lean_object* v_canonInst_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg(v_canonInst_604_);
lean_dec(v_canonInst_604_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim(lean_object* v_motive_606_, uint8_t v_t_607_, lean_object* v_h_608_, lean_object* v_canonInst_609_){
_start:
{
lean_inc(v_canonInst_609_);
return v_canonInst_609_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___boxed(lean_object* v_motive_610_, lean_object* v_t_611_, lean_object* v_h_612_, lean_object* v_canonInst_613_){
_start:
{
uint8_t v_t_boxed_614_; lean_object* v_res_615_; 
v_t_boxed_614_ = lean_unbox(v_t_611_);
v_res_615_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim(v_motive_610_, v_t_boxed_614_, v_h_612_, v_canonInst_613_);
lean_dec(v_canonInst_613_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg(lean_object* v_canonImplicit_616_){
_start:
{
lean_inc(v_canonImplicit_616_);
return v_canonImplicit_616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg___boxed(lean_object* v_canonImplicit_617_){
_start:
{
lean_object* v_res_618_; 
v_res_618_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg(v_canonImplicit_617_);
lean_dec(v_canonImplicit_617_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim(lean_object* v_motive_619_, uint8_t v_t_620_, lean_object* v_h_621_, lean_object* v_canonImplicit_622_){
_start:
{
lean_inc(v_canonImplicit_622_);
return v_canonImplicit_622_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___boxed(lean_object* v_motive_623_, lean_object* v_t_624_, lean_object* v_h_625_, lean_object* v_canonImplicit_626_){
_start:
{
uint8_t v_t_boxed_627_; lean_object* v_res_628_; 
v_t_boxed_627_ = lean_unbox(v_t_624_);
v_res_628_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim(v_motive_623_, v_t_boxed_627_, v_h_625_, v_canonImplicit_626_);
lean_dec(v_canonImplicit_626_);
return v_res_628_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg(lean_object* v_visit_629_){
_start:
{
lean_inc(v_visit_629_);
return v_visit_629_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg___boxed(lean_object* v_visit_630_){
_start:
{
lean_object* v_res_631_; 
v_res_631_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg(v_visit_630_);
lean_dec(v_visit_630_);
return v_res_631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim(lean_object* v_motive_632_, uint8_t v_t_633_, lean_object* v_h_634_, lean_object* v_visit_635_){
_start:
{
lean_inc(v_visit_635_);
return v_visit_635_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___boxed(lean_object* v_motive_636_, lean_object* v_t_637_, lean_object* v_h_638_, lean_object* v_visit_639_){
_start:
{
uint8_t v_t_boxed_640_; lean_object* v_res_641_; 
v_t_boxed_640_ = lean_unbox(v_t_637_);
v_res_641_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim(v_motive_636_, v_t_boxed_640_, v_h_638_, v_visit_639_);
lean_dec(v_visit_639_);
return v_res_641_;
}
}
static uint8_t _init_l_Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult_default(void){
_start:
{
uint8_t v___x_642_; 
v___x_642_ = 0;
return v___x_642_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult(void){
_start:
{
uint8_t v___x_643_; 
v___x_643_ = 0;
return v___x_643_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0(uint8_t v_r_656_, lean_object* v_x_657_){
_start:
{
switch(v_r_656_)
{
case 0:
{
lean_object* v___x_658_; 
v___x_658_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1));
return v___x_658_;
}
case 1:
{
lean_object* v___x_659_; 
v___x_659_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3));
return v___x_659_;
}
case 2:
{
lean_object* v___x_660_; 
v___x_660_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5));
return v___x_660_;
}
case 3:
{
lean_object* v___x_661_; 
v___x_661_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7));
return v___x_661_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___boxed(lean_object* v_r_662_, lean_object* v_x_663_){
_start:
{
uint8_t v_r_boxed_664_; lean_object* v_res_665_; 
v_r_boxed_664_ = lean_unbox(v_r_662_);
v_res_665_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0(v_r_boxed_664_, v_x_663_);
lean_dec(v_x_663_);
return v_res_665_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(lean_object* v_pinfos_668_, lean_object* v_i_669_, lean_object* v_arg_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_680_; lean_object* v___x_698_; uint8_t v___x_699_; 
v___x_698_ = lean_array_get_size(v_pinfos_668_);
v___x_699_ = lean_nat_dec_lt(v_i_669_, v___x_698_);
if (v___x_699_ == 0)
{
v___y_677_ = v_a_671_;
v___y_678_ = v_a_672_;
v___y_679_ = v_a_673_;
v___y_680_ = v_a_674_;
goto v___jp_676_;
}
else
{
lean_object* v_pinfo_700_; uint8_t v_isInstance_701_; 
v_pinfo_700_ = lean_array_fget_borrowed(v_pinfos_668_, v_i_669_);
v_isInstance_701_ = lean_ctor_get_uint8(v_pinfo_700_, sizeof(void*)*1 + 4);
if (v_isInstance_701_ == 0)
{
uint8_t v_isProp_702_; 
v_isProp_702_ = lean_ctor_get_uint8(v_pinfo_700_, sizeof(void*)*1 + 2);
if (v_isProp_702_ == 0)
{
uint8_t v___x_703_; 
v___x_703_ = l_Lean_Meta_ParamInfo_isImplicit(v_pinfo_700_);
if (v___x_703_ == 0)
{
v___y_677_ = v_a_671_;
v___y_678_ = v_a_672_;
v___y_679_ = v_a_673_;
v___y_680_ = v_a_674_;
goto v___jp_676_;
}
else
{
lean_object* v___y_704_; uint8_t v___y_705_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeFormer(v_arg_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
if (v___y_705_ == 0)
{
uint8_t v___x_706_; 
v___x_706_ = lean_unbox(v___y_704_);
lean_dec(v___y_704_);
if (v___x_706_ == 0)
{
uint8_t v___x_707_; uint8_t v_tag_708_; lean_object* v___x_709_; 
v___x_707_ = 2;
v_tag_708_ = 0;
v___x_709_ = lean_box(v___x_707_);
struct lean_results_1 _res = {v___x_709_, v_tag_708_};
return _res;
}
else
{
uint8_t v___x_710_; uint8_t v_tag_711_; lean_object* v___x_712_; 
v___x_710_ = 0;
v_tag_711_ = 0;
v___x_712_ = lean_box(v___x_710_);
struct lean_results_1 _res = {v___x_712_, v_tag_711_};
return _res;
}
}
else
{
uint8_t v_tag_713_; 
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_704_, v_tag_713_};
return _res;
}
}
}
else
{
uint8_t v___x_714_; uint8_t v_tag_715_; lean_object* v___x_716_; 
lean_dec_ref(v_arg_670_);
v___x_714_ = 3;
v_tag_715_ = 0;
v___x_716_ = lean_box(v___x_714_);
struct lean_results_1 _res = {v___x_716_, v_tag_715_};
return _res;
}
}
else
{
uint8_t v___x_717_; uint8_t v_tag_718_; lean_object* v___x_719_; 
lean_dec_ref(v_arg_670_);
v___x_717_ = 1;
v_tag_718_ = 0;
v___x_719_ = lean_box(v___x_717_);
struct lean_results_1 _res = {v___x_719_, v_tag_718_};
return _res;
}
}
v___jp_676_:
{
lean_object* v___y_681_; uint8_t v___y_682_; 
lean_inc_ref(v_arg_670_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_arg_670_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
uint8_t v___x_683_; 
v___x_683_ = lean_unbox(v___y_681_);
lean_dec(v___y_681_);
if (v___x_683_ == 0)
{
lean_object* v___y_684_; uint8_t v___y_685_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeFormer(v_arg_670_, v___y_677_, v___y_678_, v___y_679_, v___y_680_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
uint8_t v___x_686_; 
v___x_686_ = lean_unbox(v___y_684_);
lean_dec(v___y_684_);
if (v___x_686_ == 0)
{
uint8_t v___x_687_; uint8_t v_tag_688_; lean_object* v___x_689_; 
v___x_687_ = 3;
v_tag_688_ = 0;
v___x_689_ = lean_box(v___x_687_);
struct lean_results_1 _res = {v___x_689_, v_tag_688_};
return _res;
}
else
{
uint8_t v___x_690_; uint8_t v_tag_691_; lean_object* v___x_692_; 
v___x_690_ = 0;
v_tag_691_ = 0;
v___x_692_ = lean_box(v___x_690_);
struct lean_results_1 _res = {v___x_692_, v_tag_691_};
return _res;
}
}
else
{
uint8_t v_tag_693_; 
v_tag_693_ = 1;
struct lean_results_1 _res = {v___y_684_, v_tag_693_};
return _res;
}
}
else
{
uint8_t v___x_694_; uint8_t v_tag_695_; lean_object* v___x_696_; 
lean_dec_ref(v_arg_670_);
v___x_694_ = 3;
v_tag_695_ = 0;
v___x_696_ = lean_box(v___x_694_);
struct lean_results_1 _res = {v___x_696_, v_tag_695_};
return _res;
}
}
else
{
uint8_t v_tag_697_; 
lean_dec_ref(v_arg_670_);
v_tag_697_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_697_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon___boxed(lean_object* v_pinfos_720_, lean_object* v_i_721_, lean_object* v_arg_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v_pinfos_720_, v_i_721_, v_arg_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_i_721_);
lean_dec_ref(v_pinfos_720_);
return v_res_728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(lean_object* v_e_729_, lean_object* v_offset_730_){
_start:
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = lean_unsigned_to_nat(0u);
v___x_732_ = lean_nat_dec_eq(v_offset_730_, v___x_731_);
if (v___x_732_ == 0)
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = l_Lean_mkNatLit(v_offset_730_);
v___x_734_ = l_Lean_mkNatAdd(v_e_729_, v___x_733_);
return v___x_734_;
}
else
{
lean_dec(v_offset_730_);
return v_e_729_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(lean_object* v_info_737_, lean_object* v_e_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
uint8_t v_fromClass_744_; 
v_fromClass_744_ = lean_ctor_get_uint8(v_info_737_, sizeof(void*)*3);
if (v_fromClass_744_ == 0)
{
lean_object* v___y_745_; uint8_t v___y_746_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_738_, v_fromClass_744_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
if (lean_obj_tag(v___y_745_) == 1)
{
lean_object* v_val_747_; lean_object* v___x_748_; lean_object* v___y_749_; uint8_t v___y_750_; 
v_val_747_ = lean_ctor_get(v___y_745_, 0);
lean_inc(v_val_747_);
lean_dec_ref_known(v___y_745_, 1);
v___x_748_ = l_Lean_Expr_getAppFn(v_val_747_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v___x_748_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_749_ = _res.v0;
v___y_750_ = _res.v1;
}
if (v___y_750_ == 0)
{
if (!lean_is_scalar(v___y_749_))
{
lean_object* v_val_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_766_; 
v_val_751_ = lean_ctor_get(v___y_749_, 0);
v_isSharedCheck_766_ = !lean_is_exclusive(v___y_749_);
if (v_isSharedCheck_766_ == 0)
{
v___x_753_ = v___y_749_;
v_isShared_754_ = v_isSharedCheck_766_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_val_751_);
lean_dec(v___y_749_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_766_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___y_756_; uint8_t v___x_762_; 
v___x_762_ = l_Lean_Expr_isApp(v_val_747_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; 
lean_dec(v_val_747_);
v___x_763_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
v___y_756_ = v___x_763_;
goto v___jp_755_;
}
else
{
lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_764_ = l_Lean_Expr_getAppNumArgs(v_val_747_);
v___x_765_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_764_, v_val_747_);
lean_dec(v_val_747_);
lean_dec(v___x_764_);
v___y_756_ = v___x_765_;
goto v___jp_755_;
}
v___jp_755_:
{
lean_object* v___x_757_; lean_object* v___x_759_; 
v___x_757_ = l_Lean_mkAppN(v_val_751_, v___y_756_);
lean_dec_ref(v___y_756_);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 0, v___x_757_);
v___x_759_ = v___x_753_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_757_);
v___x_759_ = v_reuseFailAlloc_761_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
uint8_t v_tag_760_; 
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
}
}
else
{
lean_dec(v_val_747_);
struct lean_results_1 _res = {v___y_749_, v___y_750_};
return _res;
}
}
else
{
lean_dec(v_val_747_);
struct lean_results_1 _res = {v___y_749_, v___y_750_};
return _res;
}
}
else
{
lean_object* v___x_767_; uint8_t v_tag_768_; 
lean_dec(v___y_745_);
v___x_767_ = lean_box(0);
v_tag_768_ = 0;
struct lean_results_1 _res = {v___x_767_, v_tag_768_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
else
{
lean_object* v___x_769_; uint8_t v_tag_770_; 
lean_dec_ref(v_e_738_);
v___x_769_ = lean_box(0);
v_tag_770_ = 0;
struct lean_results_1 _res = {v___x_769_, v_tag_770_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___boxed(lean_object* v_info_771_, lean_object* v_e_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_info_771_, v_e_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
v_res_778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_778_, 0, _res.v0);
}
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
lean_dec_ref(v_info_771_);
return v_res_778_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(lean_object* v_info_779_, lean_object* v_e_780_, lean_object* v_a_781_, lean_object* v_a_782_, lean_object* v_a_783_, lean_object* v_a_784_, lean_object* v_a_785_, lean_object* v_a_786_){
_start:
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_info_779_, v_e_780_, v_a_783_, v_a_784_, v_a_785_, v_a_786_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___boxed(lean_object* v_info_790_, lean_object* v_e_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
lean_object* v_res_799_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(v_info_790_, v_e_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_, v_a_796_, v_a_797_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v_a_797_);
lean_dec_ref(v_a_796_);
lean_dec(v_a_795_);
lean_dec_ref(v_a_794_);
lean_dec(v_a_793_);
lean_dec_ref(v_a_792_);
lean_dec_ref(v_info_790_);
return v_res_799_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(lean_object* v_e_800_){
_start:
{
lean_object* v___x_801_; uint8_t v___x_802_; 
v___x_801_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3));
v___x_802_ = l_Lean_Expr_isConstOf(v_e_800_, v___x_801_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat___boxed(lean_object* v_e_803_){
_start:
{
uint8_t v_res_804_; lean_object* v_r_805_; 
v_res_804_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_e_803_);
lean_dec_ref(v_e_803_);
v_r_805_ = lean_box(v_res_804_);
return v_r_805_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(lean_object* v_e_839_){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; uint8_t v___x_842_; 
v___x_840_ = l_Lean_Expr_cleanupAnnotations(v_e_839_);
v___x_841_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1));
v___x_842_ = l_Lean_Expr_isConstOf(v___x_840_, v___x_841_);
if (v___x_842_ == 0)
{
uint8_t v___x_843_; 
v___x_843_ = l_Lean_Expr_isApp(v___x_840_);
if (v___x_843_ == 0)
{
lean_dec_ref(v___x_840_);
return v___x_843_;
}
else
{
lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; 
v___x_844_ = l_Lean_Expr_appFnCleanup___redArg(v___x_840_);
lean_dec_ref(v___x_840_);
v___x_845_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3));
v___x_846_ = l_Lean_Expr_isConstOf(v___x_844_, v___x_845_);
if (v___x_846_ == 0)
{
uint8_t v___x_847_; 
v___x_847_ = l_Lean_Expr_isApp(v___x_844_);
if (v___x_847_ == 0)
{
lean_dec_ref(v___x_844_);
return v___x_847_;
}
else
{
lean_object* v___x_848_; uint8_t v___x_849_; 
v___x_848_ = l_Lean_Expr_appFnCleanup___redArg(v___x_844_);
lean_dec_ref(v___x_844_);
v___x_849_ = l_Lean_Expr_isApp(v___x_848_);
if (v___x_849_ == 0)
{
lean_dec_ref(v___x_848_);
return v___x_849_;
}
else
{
lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_850_ = l_Lean_Expr_appFnCleanup___redArg(v___x_848_);
lean_dec_ref(v___x_848_);
v___x_851_ = l_Lean_Expr_isApp(v___x_850_);
if (v___x_851_ == 0)
{
lean_dec_ref(v___x_850_);
return v___x_851_;
}
else
{
lean_object* v___x_852_; uint8_t v___x_853_; 
v___x_852_ = l_Lean_Expr_appFnCleanup___redArg(v___x_850_);
lean_dec_ref(v___x_850_);
v___x_853_ = l_Lean_Expr_isApp(v___x_852_);
if (v___x_853_ == 0)
{
lean_dec_ref(v___x_852_);
return v___x_853_;
}
else
{
lean_object* v___x_854_; uint8_t v___x_855_; 
v___x_854_ = l_Lean_Expr_appFnCleanup___redArg(v___x_852_);
lean_dec_ref(v___x_852_);
v___x_855_ = l_Lean_Expr_isApp(v___x_854_);
if (v___x_855_ == 0)
{
lean_dec_ref(v___x_854_);
return v___x_855_;
}
else
{
lean_object* v_arg_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v_arg_856_ = lean_ctor_get(v___x_854_, 1);
lean_inc_ref(v_arg_856_);
v___x_857_ = l_Lean_Expr_appFnCleanup___redArg(v___x_854_);
lean_dec_ref(v___x_854_);
v___x_858_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6));
v___x_859_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_860_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9));
v___x_861_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_860_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; uint8_t v___x_863_; 
v___x_862_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12));
v___x_863_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; uint8_t v___x_865_; 
v___x_864_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15));
v___x_865_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_864_);
if (v___x_865_ == 0)
{
lean_object* v___x_866_; uint8_t v___x_867_; 
v___x_866_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18));
v___x_867_ = l_Lean_Expr_isConstOf(v___x_857_, v___x_866_);
lean_dec_ref(v___x_857_);
if (v___x_867_ == 0)
{
lean_dec_ref(v_arg_856_);
return v___x_867_;
}
else
{
uint8_t v___x_868_; 
v___x_868_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_856_);
lean_dec_ref(v_arg_856_);
return v___x_868_;
}
}
else
{
uint8_t v___x_869_; 
lean_dec_ref(v___x_857_);
v___x_869_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_856_);
lean_dec_ref(v_arg_856_);
return v___x_869_;
}
}
else
{
uint8_t v___x_870_; 
lean_dec_ref(v___x_857_);
v___x_870_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_856_);
lean_dec_ref(v_arg_856_);
return v___x_870_;
}
}
else
{
uint8_t v___x_871_; 
lean_dec_ref(v___x_857_);
v___x_871_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_856_);
lean_dec_ref(v_arg_856_);
return v___x_871_;
}
}
else
{
uint8_t v___x_872_; 
lean_dec_ref(v___x_857_);
v___x_872_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_856_);
lean_dec_ref(v_arg_856_);
return v___x_872_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_844_);
return v___x_846_;
}
}
}
else
{
lean_dec_ref(v___x_840_);
return v___x_842_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___boxed(lean_object* v_e_873_){
_start:
{
uint8_t v_res_874_; lean_object* v_r_875_; 
v_res_874_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(v_e_873_);
lean_dec_ref(v_e_873_);
v_r_875_ = lean_box(v_res_874_);
return v_r_875_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1(void){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__0));
v___x_878_ = l_Lean_stringToMessageData(v___x_877_);
return v___x_878_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__2));
v___x_881_ = l_Lean_stringToMessageData(v___x_880_);
return v___x_881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(lean_object* v_e_882_, lean_object* v_inst_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_){
_start:
{
lean_object* v___y_891_; uint8_t v___y_892_; 
lean_inc_ref(v_inst_883_);
lean_inc_ref(v_e_882_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isDefEqI___redArg(v_e_882_, v_inst_883_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
v___y_891_ = _res.v0;
v___y_892_ = _res.v1;
}
if (v___y_892_ == 0)
{
uint8_t v___x_893_; 
v___x_893_ = lean_unbox(v___y_891_);
lean_dec(v___y_891_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___y_901_; uint8_t v___y_902_; 
v___x_894_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1);
lean_inc_ref(v_e_882_);
v___x_895_ = l_Lean_indentExpr(v_e_882_);
v___x_896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3);
v___x_898_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
v___x_899_ = l_Lean_indentExpr(v_inst_883_);
v___x_900_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_898_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_884_);
v___y_901_ = _res.v0;
v___y_902_ = _res.v1;
}
if (v___y_902_ == 0)
{
uint8_t v_verbose_903_; 
v_verbose_903_ = lean_ctor_get_uint8(v___y_901_, 0);
lean_dec(v___y_901_);
if (v_verbose_903_ == 0)
{
uint8_t v_tag_904_; 
lean_dec_ref_known(v___x_900_, 2);
v_tag_904_ = 0;
struct lean_results_1 _res = {v_e_882_, v_tag_904_};
return _res;
}
else
{
lean_object* v___y_905_; uint8_t v___y_906_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_900_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
if (v___y_906_ == 0)
{
uint8_t v_tag_907_; 
lean_dec(v___y_905_);
v_tag_907_ = 0;
struct lean_results_1 _res = {v_e_882_, v_tag_907_};
return _res;
}
else
{
uint8_t v_tag_908_; 
lean_dec_ref(v_e_882_);
v_tag_908_ = 1;
struct lean_results_1 _res = {v___y_905_, v_tag_908_};
return _res;
}
}
}
else
{
uint8_t v_tag_909_; 
lean_dec_ref_known(v___x_900_, 2);
lean_dec_ref(v_e_882_);
v_tag_909_ = 1;
struct lean_results_1 _res = {v___y_901_, v_tag_909_};
return _res;
}
}
else
{
uint8_t v_tag_910_; 
lean_dec_ref(v_e_882_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v_inst_883_, v_tag_910_};
return _res;
}
}
else
{
uint8_t v_tag_911_; 
lean_dec_ref(v_inst_883_);
lean_dec_ref(v_e_882_);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___y_891_, v_tag_911_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___boxed(lean_object* v_e_912_, lean_object* v_inst_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_e_912_, v_inst_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
v_res_921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_921_, 0, _res.v0);
}
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(lean_object* v_a_922_, lean_object* v_b_923_, lean_object* v_x_924_){
_start:
{
if (!lean_is_scalar(v_x_924_))
{
lean_object* v_key_925_; lean_object* v_value_926_; lean_object* v_tail_927_; lean_object* v___x_929_; uint8_t v_isShared_930_; uint8_t v_isSharedCheck_939_; 
v_key_925_ = lean_ctor_get(v_x_924_, 0);
v_value_926_ = lean_ctor_get(v_x_924_, 1);
v_tail_927_ = lean_ctor_get(v_x_924_, 2);
v_isSharedCheck_939_ = !lean_is_exclusive(v_x_924_);
if (v_isSharedCheck_939_ == 0)
{
v___x_929_ = v_x_924_;
v_isShared_930_ = v_isSharedCheck_939_;
goto v_resetjp_928_;
}
else
{
lean_inc(v_tail_927_);
lean_inc(v_value_926_);
lean_inc(v_key_925_);
lean_dec(v_x_924_);
v___x_929_ = lean_box(0);
v_isShared_930_ = v_isSharedCheck_939_;
goto v_resetjp_928_;
}
v_resetjp_928_:
{
uint8_t v___x_931_; 
v___x_931_ = lean_expr_eqv(v_key_925_, v_a_922_);
if (v___x_931_ == 0)
{
lean_object* v___x_932_; lean_object* v___x_934_; 
v___x_932_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_922_, v_b_923_, v_tail_927_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 2, v___x_932_);
v___x_934_ = v___x_929_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_935_; 
v_reuseFailAlloc_935_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_935_, 0, v_key_925_);
lean_ctor_set(v_reuseFailAlloc_935_, 1, v_value_926_);
lean_ctor_set(v_reuseFailAlloc_935_, 2, v___x_932_);
v___x_934_ = v_reuseFailAlloc_935_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
return v___x_934_;
}
}
else
{
lean_object* v___x_937_; 
lean_dec(v_value_926_);
lean_dec(v_key_925_);
if (v_isShared_930_ == 0)
{
lean_ctor_set(v___x_929_, 1, v_b_923_);
lean_ctor_set(v___x_929_, 0, v_a_922_);
v___x_937_ = v___x_929_;
goto v_reusejp_936_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_a_922_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v_b_923_);
lean_ctor_set(v_reuseFailAlloc_938_, 2, v_tail_927_);
v___x_937_ = v_reuseFailAlloc_938_;
goto v_reusejp_936_;
}
v_reusejp_936_:
{
return v___x_937_;
}
}
}
}
else
{
lean_dec(v_b_923_);
lean_dec_ref(v_a_922_);
return v_x_924_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(lean_object* v_a_940_, lean_object* v_x_941_){
_start:
{
if (!lean_is_scalar(v_x_941_))
{
lean_object* v_key_943_; lean_object* v_tail_944_; uint8_t v___x_945_; 
v_key_943_ = lean_ctor_get(v_x_941_, 0);
v_tail_944_ = lean_ctor_get(v_x_941_, 2);
v___x_945_ = lean_expr_eqv(v_key_943_, v_a_940_);
if (v___x_945_ == 0)
{
v_x_941_ = v_tail_944_;
goto _start;
}
else
{
return v___x_945_;
}
}
else
{
uint8_t v___x_942_; 
v___x_942_ = 0;
return v___x_942_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg___boxed(lean_object* v_a_947_, lean_object* v_x_948_){
_start:
{
uint8_t v_res_949_; lean_object* v_r_950_; 
v_res_949_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_947_, v_x_948_);
lean_dec(v_x_948_);
lean_dec_ref(v_a_947_);
v_r_950_ = lean_box(v_res_949_);
return v_r_950_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35___redArg(lean_object* v_x_951_, lean_object* v_x_952_){
_start:
{
if (!lean_is_scalar(v_x_952_))
{
lean_object* v_key_953_; lean_object* v_value_954_; lean_object* v_tail_955_; lean_object* v___x_957_; uint8_t v_isShared_958_; uint8_t v_isSharedCheck_978_; 
v_key_953_ = lean_ctor_get(v_x_952_, 0);
v_value_954_ = lean_ctor_get(v_x_952_, 1);
v_tail_955_ = lean_ctor_get(v_x_952_, 2);
v_isSharedCheck_978_ = !lean_is_exclusive(v_x_952_);
if (v_isSharedCheck_978_ == 0)
{
v___x_957_ = v_x_952_;
v_isShared_958_ = v_isSharedCheck_978_;
goto v_resetjp_956_;
}
else
{
lean_inc(v_tail_955_);
lean_inc(v_value_954_);
lean_inc(v_key_953_);
lean_dec(v_x_952_);
v___x_957_ = lean_box(0);
v_isShared_958_ = v_isSharedCheck_978_;
goto v_resetjp_956_;
}
v_resetjp_956_:
{
lean_object* v___x_959_; uint64_t v___x_960_; uint64_t v___x_961_; uint64_t v___x_962_; uint64_t v_fold_963_; uint64_t v___x_964_; uint64_t v___x_965_; uint64_t v___x_966_; size_t v___x_967_; size_t v___x_968_; size_t v___x_969_; size_t v___x_970_; size_t v___x_971_; lean_object* v___x_972_; lean_object* v___x_974_; 
v___x_959_ = lean_array_get_size(v_x_951_);
v___x_960_ = l_Lean_Expr_hash(v_key_953_);
v___x_961_ = 32ULL;
v___x_962_ = lean_uint64_shift_right(v___x_960_, v___x_961_);
v_fold_963_ = lean_uint64_xor(v___x_960_, v___x_962_);
v___x_964_ = 16ULL;
v___x_965_ = lean_uint64_shift_right(v_fold_963_, v___x_964_);
v___x_966_ = lean_uint64_xor(v_fold_963_, v___x_965_);
v___x_967_ = lean_uint64_to_usize(v___x_966_);
v___x_968_ = lean_usize_of_nat(v___x_959_);
v___x_969_ = ((size_t)1ULL);
v___x_970_ = lean_usize_sub(v___x_968_, v___x_969_);
v___x_971_ = lean_usize_land(v___x_967_, v___x_970_);
v___x_972_ = lean_array_uget_borrowed(v_x_951_, v___x_971_);
lean_inc(v___x_972_);
if (v_isShared_958_ == 0)
{
lean_ctor_set(v___x_957_, 2, v___x_972_);
v___x_974_ = v___x_957_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_977_; 
v_reuseFailAlloc_977_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_977_, 0, v_key_953_);
lean_ctor_set(v_reuseFailAlloc_977_, 1, v_value_954_);
lean_ctor_set(v_reuseFailAlloc_977_, 2, v___x_972_);
v___x_974_ = v_reuseFailAlloc_977_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
lean_object* v___x_975_; 
v___x_975_ = lean_array_uset(v_x_951_, v___x_971_, v___x_974_);
v_x_951_ = v___x_975_;
v_x_952_ = v_tail_955_;
goto _start;
}
}
}
else
{
return v_x_951_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(lean_object* v_i_979_, lean_object* v_source_980_, lean_object* v_target_981_){
_start:
{
lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_982_ = lean_array_get_size(v_source_980_);
v___x_983_ = lean_nat_dec_lt(v_i_979_, v___x_982_);
if (v___x_983_ == 0)
{
lean_dec_ref(v_source_980_);
lean_dec(v_i_979_);
return v_target_981_;
}
else
{
lean_object* v_xs_984_; lean_object* v_es_985_; lean_object* v___x_986_; lean_object* v_source_987_; lean_object* v_target_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v_xs_984_ = lean_ensure_exclusive_array(v_source_980_);
v_es_985_ = lean_array_fget_borrowed(v_xs_984_, v_i_979_);
v___x_986_ = lean_box(0);
v_source_987_ = lean_array_fset_exclusive_no_dec(v_xs_984_, v_i_979_, v___x_986_);
v_target_988_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35___redArg(v_target_981_, v_es_985_);
v___x_989_ = lean_unsigned_to_nat(1u);
v___x_990_ = lean_nat_add(v_i_979_, v___x_989_);
lean_dec(v_i_979_);
v_i_979_ = v___x_990_;
v_source_980_ = v_source_987_;
v_target_981_ = v_target_988_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(lean_object* v_data_992_){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v_nbuckets_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
v___x_993_ = lean_array_get_size(v_data_992_);
v___x_994_ = lean_unsigned_to_nat(2u);
v_nbuckets_995_ = lean_nat_mul(v___x_993_, v___x_994_);
v___x_996_ = lean_unsigned_to_nat(0u);
v___x_997_ = lean_box(0);
v___x_998_ = lean_mk_array(v_nbuckets_995_, v___x_997_);
v___x_999_ = lean_array_propagate_mark(v_data_992_, v___x_998_);
v___x_1000_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(v___x_996_, v_data_992_, v___x_999_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(lean_object* v_m_1001_, lean_object* v_a_1002_, lean_object* v_b_1003_){
_start:
{
lean_object* v_size_1004_; lean_object* v_buckets_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1048_; 
v_size_1004_ = lean_ctor_get(v_m_1001_, 0);
v_buckets_1005_ = lean_ctor_get(v_m_1001_, 1);
v_isSharedCheck_1048_ = !lean_is_exclusive(v_m_1001_);
if (v_isSharedCheck_1048_ == 0)
{
v___x_1007_ = v_m_1001_;
v_isShared_1008_ = v_isSharedCheck_1048_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_buckets_1005_);
lean_inc(v_size_1004_);
lean_dec(v_m_1001_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1048_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v___x_1009_; uint64_t v___x_1010_; uint64_t v___x_1011_; uint64_t v___x_1012_; uint64_t v_fold_1013_; uint64_t v___x_1014_; uint64_t v___x_1015_; uint64_t v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; size_t v___x_1019_; size_t v___x_1020_; size_t v___x_1021_; lean_object* v_bkt_1022_; uint8_t v___x_1023_; 
v___x_1009_ = lean_array_get_size(v_buckets_1005_);
v___x_1010_ = l_Lean_Expr_hash(v_a_1002_);
v___x_1011_ = 32ULL;
v___x_1012_ = lean_uint64_shift_right(v___x_1010_, v___x_1011_);
v_fold_1013_ = lean_uint64_xor(v___x_1010_, v___x_1012_);
v___x_1014_ = 16ULL;
v___x_1015_ = lean_uint64_shift_right(v_fold_1013_, v___x_1014_);
v___x_1016_ = lean_uint64_xor(v_fold_1013_, v___x_1015_);
v___x_1017_ = lean_uint64_to_usize(v___x_1016_);
v___x_1018_ = lean_usize_of_nat(v___x_1009_);
v___x_1019_ = ((size_t)1ULL);
v___x_1020_ = lean_usize_sub(v___x_1018_, v___x_1019_);
v___x_1021_ = lean_usize_land(v___x_1017_, v___x_1020_);
v_bkt_1022_ = lean_array_uget_borrowed(v_buckets_1005_, v___x_1021_);
v___x_1023_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_1002_, v_bkt_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v_size_x27_1025_; lean_object* v___x_1026_; lean_object* v_buckets_x27_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v___x_1033_; 
v___x_1024_ = lean_unsigned_to_nat(1u);
v_size_x27_1025_ = lean_nat_add(v_size_1004_, v___x_1024_);
lean_dec(v_size_1004_);
lean_inc(v_bkt_1022_);
v___x_1026_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1026_, 0, v_a_1002_);
lean_ctor_set(v___x_1026_, 1, v_b_1003_);
lean_ctor_set(v___x_1026_, 2, v_bkt_1022_);
v_buckets_x27_1027_ = lean_array_uset(v_buckets_1005_, v___x_1021_, v___x_1026_);
v___x_1028_ = lean_unsigned_to_nat(4u);
v___x_1029_ = lean_nat_mul(v_size_x27_1025_, v___x_1028_);
v___x_1030_ = lean_unsigned_to_nat(3u);
v___x_1031_ = lean_nat_div(v___x_1029_, v___x_1030_);
lean_dec(v___x_1029_);
v___x_1032_ = lean_array_get_size(v_buckets_x27_1027_);
v___x_1033_ = lean_nat_dec_le(v___x_1031_, v___x_1032_);
lean_dec(v___x_1031_);
if (v___x_1033_ == 0)
{
lean_object* v_val_1034_; lean_object* v___x_1036_; 
v_val_1034_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(v_buckets_x27_1027_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v_val_1034_);
lean_ctor_set(v___x_1007_, 0, v_size_x27_1025_);
v___x_1036_ = v___x_1007_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1037_; 
v_reuseFailAlloc_1037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1037_, 0, v_size_x27_1025_);
lean_ctor_set(v_reuseFailAlloc_1037_, 1, v_val_1034_);
v___x_1036_ = v_reuseFailAlloc_1037_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
return v___x_1036_;
}
}
else
{
lean_object* v___x_1039_; 
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v_buckets_x27_1027_);
lean_ctor_set(v___x_1007_, 0, v_size_x27_1025_);
v___x_1039_ = v___x_1007_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_size_x27_1025_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_buckets_x27_1027_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
return v___x_1039_;
}
}
}
else
{
lean_object* v___x_1041_; lean_object* v_buckets_x27_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1046_; 
lean_inc(v_bkt_1022_);
v___x_1041_ = lean_box(0);
v_buckets_x27_1042_ = lean_array_uset(v_buckets_1005_, v___x_1021_, v___x_1041_);
v___x_1043_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_1002_, v_b_1003_, v_bkt_1022_);
v___x_1044_ = lean_array_uset(v_buckets_x27_1042_, v___x_1021_, v___x_1043_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 1, v___x_1044_);
v___x_1046_ = v___x_1007_;
goto v_reusejp_1045_;
}
else
{
lean_object* v_reuseFailAlloc_1047_; 
v_reuseFailAlloc_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1047_, 0, v_size_1004_);
lean_ctor_set(v_reuseFailAlloc_1047_, 1, v___x_1044_);
v___x_1046_ = v_reuseFailAlloc_1047_;
goto v_reusejp_1045_;
}
v_reusejp_1045_:
{
return v___x_1046_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0(lean_object* v_k_1049_, uint8_t v___y_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = lean_box(v___y_1050_);
lean_inc(v___y_1057_);
lean_inc_ref(v___y_1056_);
lean_inc(v___y_1055_);
lean_inc_ref(v___y_1054_);
lean_inc(v___y_1052_);
lean_inc_ref(v___y_1051_);
v___x_1060_ = lean_apply_9(v_k_1049_, v_b_1053_, v___x_1059_, v___y_1051_, v___y_1052_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1060_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1060_);
lean_dec_ref(v___x_1060_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0___boxed(lean_object* v_k_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v_b_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
uint8_t v___y_59569__boxed_1071_; lean_object* v_res_1072_; 
v___y_59569__boxed_1071_ = lean_unbox(v___y_1062_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0(v_k_1061_, v___y_59569__boxed_1071_, v___y_1063_, v___y_1064_, v_b_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1072_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1064_);
lean_dec_ref(v___y_1063_);
return v_res_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(lean_object* v_name_1073_, uint8_t v_bi_1074_, lean_object* v_type_1075_, lean_object* v_k_1076_, uint8_t v_kind_1077_, uint8_t v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_){
_start:
{
lean_object* v___x_1086_; lean_object* v___f_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; 
v___x_1086_ = lean_box(v___y_1078_);
lean_inc(v___y_1080_);
lean_inc_ref(v___y_1079_);
v___f_1087_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1087_, 0, v_k_1076_);
lean_closure_set(v___f_1087_, 1, v___x_1086_);
lean_closure_set(v___f_1087_, 2, v___y_1079_);
lean_closure_set(v___f_1087_, 3, v___y_1080_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1073_, v_bi_1074_, v_type_1075_, v___f_1087_, v_kind_1077_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_);
v___y_1088_ = _res.v0;
v___y_1089_ = _res.v1;
}
if (v___y_1089_ == 0)
{
struct lean_results_1 _res = {v___y_1088_, v___y_1089_};
return _res;
}
else
{
uint8_t v_tag_1090_; 
v_tag_1090_ = 1;
struct lean_results_1 _res = {v___y_1088_, v_tag_1090_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg___boxed(lean_object* v_name_1091_, lean_object* v_bi_1092_, lean_object* v_type_1093_, lean_object* v_k_1094_, lean_object* v_kind_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
uint8_t v_bi_boxed_1104_; uint8_t v_kind_boxed_1105_; uint8_t v___y_59600__boxed_1106_; lean_object* v_res_1107_; 
v_bi_boxed_1104_ = lean_unbox(v_bi_1092_);
v_kind_boxed_1105_ = lean_unbox(v_kind_1095_);
v___y_59600__boxed_1106_ = lean_unbox(v___y_1096_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(v_name_1091_, v_bi_boxed_1104_, v_type_1093_, v_k_1094_, v_kind_boxed_1105_, v___y_59600__boxed_1106_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
v_res_1107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1107_, 0, _res.v0);
}
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
return v_res_1107_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(lean_object* v_declName_1108_, lean_object* v___y_1109_){
_start:
{
lean_object* v___x_1111_; lean_object* v_env_1112_; uint8_t v___x_1113_; uint8_t v_tag_1114_; lean_object* v___x_1115_; 
v___x_1111_ = lean_st_ref_get(v___y_1109_);
v_env_1112_ = lean_ctor_get(v___x_1111_, 0);
lean_inc_ref(v_env_1112_);
lean_dec(v___x_1111_);
v___x_1113_ = l_Lean_Meta_isMatcherCore(v_env_1112_, v_declName_1108_);
lean_dec_ref(v_env_1112_);
v_tag_1114_ = 0;
v___x_1115_ = lean_box(v___x_1113_);
struct lean_results_1 _res = {v___x_1115_, v_tag_1114_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg___boxed(lean_object* v_declName_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
return v_res_1119_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(lean_object* v_declName_1120_, lean_object* v___y_1121_){
_start:
{
lean_object* v___x_1123_; lean_object* v_env_1124_; lean_object* v___x_1125_; uint8_t v_tag_1126_; 
v___x_1123_ = lean_st_ref_get(v___y_1121_);
v_env_1124_ = lean_ctor_get(v___x_1123_, 0);
lean_inc_ref(v_env_1124_);
lean_dec(v___x_1123_);
v___x_1125_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1124_, v_declName_1120_);
lean_dec_ref(v_env_1124_);
v_tag_1126_ = 0;
struct lean_results_1 _res = {v___x_1125_, v_tag_1126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg___boxed(lean_object* v_declName_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v_res_1130_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_1127_, v___y_1128_);
v_res_1130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1130_, 0, _res.v0);
}
lean_dec(v___y_1128_);
return v_res_1130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(lean_object* v_msgData_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v___x_1137_; lean_object* v_env_1138_; uint8_t v___x_1139_; lean_object* v_env_1140_; lean_object* v___x_1141_; lean_object* v_toCold_1142_; lean_object* v_mctx_1143_; lean_object* v_lctx_1144_; lean_object* v_options_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; uint8_t v_tag_1148_; 
v___x_1137_ = lean_st_ref_get(v___y_1135_);
v_env_1138_ = lean_ctor_get(v___x_1137_, 0);
lean_inc_ref(v_env_1138_);
lean_dec(v___x_1137_);
v___x_1139_ = 0;
v_env_1140_ = l_Lean_Environment_setRecordingDeps(v_env_1138_, v___x_1139_);
v___x_1141_ = lean_st_ref_get(v___y_1133_);
v_toCold_1142_ = lean_ctor_get(v___y_1134_, 0);
v_mctx_1143_ = lean_ctor_get(v___x_1141_, 0);
lean_inc_ref(v_mctx_1143_);
lean_dec(v___x_1141_);
v_lctx_1144_ = lean_ctor_get(v___y_1132_, 2);
v_options_1145_ = lean_ctor_get(v_toCold_1142_, 2);
lean_inc_ref(v_options_1145_);
lean_inc_ref(v_lctx_1144_);
v___x_1146_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1146_, 0, v_env_1140_);
lean_ctor_set(v___x_1146_, 1, v_mctx_1143_);
lean_ctor_set(v___x_1146_, 2, v_lctx_1144_);
lean_ctor_set(v___x_1146_, 3, v_options_1145_);
v___x_1147_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1147_, 0, v___x_1146_);
lean_ctor_set(v___x_1147_, 1, v_msgData_1131_);
v_tag_1148_ = 0;
struct lean_results_1 _res = {v___x_1147_, v_tag_1148_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24___boxed(lean_object* v_msgData_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_){
_start:
{
lean_object* v_res_1155_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(v_msgData_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_);
v_res_1155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1155_, 0, _res.v0);
}
lean_dec(v___y_1153_);
lean_dec_ref(v___y_1152_);
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
return v_res_1155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(lean_object* v_cls_1159_, lean_object* v_msg_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_){
_start:
{
lean_object* v_ref_1166_; lean_object* v___y_1167_; uint8_t v___y_1168_; lean_object* v___x_1169_; lean_object* v_traceState_1170_; lean_object* v_env_1171_; lean_object* v_nextMacroScope_1172_; lean_object* v_ngen_1173_; lean_object* v_auxDeclNGen_1174_; lean_object* v_cache_1175_; lean_object* v_recordedDeps_1176_; lean_object* v_messages_1177_; lean_object* v_infoState_1178_; lean_object* v_snapshotTasks_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1207_; 
v_ref_1166_ = lean_ctor_get(v___y_1163_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(v_msg_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
v___x_1169_ = lean_st_ref_take(v___y_1164_);
v_traceState_1170_ = lean_ctor_get(v___x_1169_, 4);
v_env_1171_ = lean_ctor_get(v___x_1169_, 0);
v_nextMacroScope_1172_ = lean_ctor_get(v___x_1169_, 1);
v_ngen_1173_ = lean_ctor_get(v___x_1169_, 2);
v_auxDeclNGen_1174_ = lean_ctor_get(v___x_1169_, 3);
v_cache_1175_ = lean_ctor_get(v___x_1169_, 5);
v_recordedDeps_1176_ = lean_ctor_get(v___x_1169_, 6);
v_messages_1177_ = lean_ctor_get(v___x_1169_, 7);
v_infoState_1178_ = lean_ctor_get(v___x_1169_, 8);
v_snapshotTasks_1179_ = lean_ctor_get(v___x_1169_, 9);
v_isSharedCheck_1207_ = !lean_is_exclusive(v___x_1169_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1181_ = v___x_1169_;
v_isShared_1182_ = v_isSharedCheck_1207_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_snapshotTasks_1179_);
lean_inc(v_infoState_1178_);
lean_inc(v_messages_1177_);
lean_inc(v_recordedDeps_1176_);
lean_inc(v_cache_1175_);
lean_inc(v_traceState_1170_);
lean_inc(v_auxDeclNGen_1174_);
lean_inc(v_ngen_1173_);
lean_inc(v_nextMacroScope_1172_);
lean_inc(v_env_1171_);
lean_dec(v___x_1169_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1207_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
uint64_t v_tid_1183_; lean_object* v_traces_1184_; lean_object* v___x_1186_; uint8_t v_isShared_1187_; uint8_t v_isSharedCheck_1206_; 
v_tid_1183_ = lean_ctor_get_uint64(v_traceState_1170_, sizeof(void*)*1);
v_traces_1184_ = lean_ctor_get(v_traceState_1170_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_traceState_1170_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1186_ = v_traceState_1170_;
v_isShared_1187_ = v_isSharedCheck_1206_;
goto v_resetjp_1185_;
}
else
{
lean_inc(v_traces_1184_);
lean_dec(v_traceState_1170_);
v___x_1186_ = lean_box(0);
v_isShared_1187_ = v_isSharedCheck_1206_;
goto v_resetjp_1185_;
}
v_resetjp_1185_:
{
lean_object* v___x_1188_; lean_object* v___x_1189_; double v___x_1190_; uint8_t v___x_1191_; lean_object* v___x_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1197_; lean_object* v___x_1199_; 
v___x_1188_ = lean_box(0);
v___x_1189_ = lean_box(0);
v___x_1190_ = lean_float_of_bits(0ULL);
v___x_1191_ = 0;
v___x_1192_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0));
v___x_1193_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1193_, 0, v_cls_1159_);
lean_ctor_set(v___x_1193_, 1, v___x_1189_);
lean_ctor_set(v___x_1193_, 2, v___x_1192_);
lean_ctor_set_float(v___x_1193_, sizeof(void*)*3, v___x_1190_);
lean_ctor_set_float(v___x_1193_, sizeof(void*)*3 + 8, v___x_1190_);
lean_ctor_set_uint8(v___x_1193_, sizeof(void*)*3 + 16, v___x_1191_);
v___x_1194_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1));
v___x_1195_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1195_, 0, v___x_1193_);
lean_ctor_set(v___x_1195_, 1, v___y_1167_);
lean_ctor_set(v___x_1195_, 2, v___x_1194_);
lean_inc(v_ref_1166_);
v___x_1196_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1196_, 0, v_ref_1166_);
lean_ctor_set(v___x_1196_, 1, v___x_1195_);
v___x_1197_ = l_Lean_PersistentArray_push___redArg(v_traces_1184_, v___x_1196_);
if (v_isShared_1187_ == 0)
{
lean_ctor_set(v___x_1186_, 0, v___x_1197_);
v___x_1199_ = v___x_1186_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1197_);
lean_ctor_set_uint64(v_reuseFailAlloc_1205_, sizeof(void*)*1, v_tid_1183_);
v___x_1199_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1201_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 4, v___x_1199_);
v___x_1201_ = v___x_1181_;
goto v_reusejp_1200_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_env_1171_);
lean_ctor_set(v_reuseFailAlloc_1204_, 1, v_nextMacroScope_1172_);
lean_ctor_set(v_reuseFailAlloc_1204_, 2, v_ngen_1173_);
lean_ctor_set(v_reuseFailAlloc_1204_, 3, v_auxDeclNGen_1174_);
lean_ctor_set(v_reuseFailAlloc_1204_, 4, v___x_1199_);
lean_ctor_set(v_reuseFailAlloc_1204_, 5, v_cache_1175_);
lean_ctor_set(v_reuseFailAlloc_1204_, 6, v_recordedDeps_1176_);
lean_ctor_set(v_reuseFailAlloc_1204_, 7, v_messages_1177_);
lean_ctor_set(v_reuseFailAlloc_1204_, 8, v_infoState_1178_);
lean_ctor_set(v_reuseFailAlloc_1204_, 9, v_snapshotTasks_1179_);
v___x_1201_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1200_;
}
v_reusejp_1200_:
{
lean_object* v___x_1202_; uint8_t v_tag_1203_; 
v___x_1202_ = lean_st_ref_put(v___y_1164_, v___x_1201_);
v_tag_1203_ = 0;
struct lean_results_1 _res = {v___x_1188_, v_tag_1203_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___boxed(lean_object* v_cls_1208_, lean_object* v_msg_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_){
_start:
{
lean_object* v_res_1215_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v_cls_1208_, v_msg_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v_res_1215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1215_, 0, _res.v0);
}
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec_ref(v___y_1210_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(lean_object* v_a_1216_, lean_object* v_x_1217_){
_start:
{
if (!lean_is_scalar(v_x_1217_))
{
lean_object* v_key_1219_; lean_object* v_value_1220_; lean_object* v_tail_1221_; uint8_t v___x_1222_; 
v_key_1219_ = lean_ctor_get(v_x_1217_, 0);
v_value_1220_ = lean_ctor_get(v_x_1217_, 1);
v_tail_1221_ = lean_ctor_get(v_x_1217_, 2);
v___x_1222_ = lean_expr_eqv(v_key_1219_, v_a_1216_);
if (v___x_1222_ == 0)
{
v_x_1217_ = v_tail_1221_;
goto _start;
}
else
{
lean_object* v___x_1224_; 
lean_inc(v_value_1220_);
v___x_1224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1224_, 0, v_value_1220_);
return v___x_1224_;
}
}
else
{
lean_object* v___x_1218_; 
v___x_1218_ = lean_box(0);
return v___x_1218_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg___boxed(lean_object* v_a_1225_, lean_object* v_x_1226_){
_start:
{
lean_object* v_res_1227_; 
v_res_1227_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_1225_, v_x_1226_);
lean_dec(v_x_1226_);
lean_dec_ref(v_a_1225_);
return v_res_1227_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(lean_object* v_m_1228_, lean_object* v_a_1229_){
_start:
{
lean_object* v_buckets_1230_; lean_object* v___x_1231_; uint64_t v___x_1232_; uint64_t v___x_1233_; uint64_t v___x_1234_; uint64_t v_fold_1235_; uint64_t v___x_1236_; uint64_t v___x_1237_; uint64_t v___x_1238_; size_t v___x_1239_; size_t v___x_1240_; size_t v___x_1241_; size_t v___x_1242_; size_t v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v_buckets_1230_ = lean_ctor_get(v_m_1228_, 1);
v___x_1231_ = lean_array_get_size(v_buckets_1230_);
v___x_1232_ = l_Lean_Expr_hash(v_a_1229_);
v___x_1233_ = 32ULL;
v___x_1234_ = lean_uint64_shift_right(v___x_1232_, v___x_1233_);
v_fold_1235_ = lean_uint64_xor(v___x_1232_, v___x_1234_);
v___x_1236_ = 16ULL;
v___x_1237_ = lean_uint64_shift_right(v_fold_1235_, v___x_1236_);
v___x_1238_ = lean_uint64_xor(v_fold_1235_, v___x_1237_);
v___x_1239_ = lean_uint64_to_usize(v___x_1238_);
v___x_1240_ = lean_usize_of_nat(v___x_1231_);
v___x_1241_ = ((size_t)1ULL);
v___x_1242_ = lean_usize_sub(v___x_1240_, v___x_1241_);
v___x_1243_ = lean_usize_land(v___x_1239_, v___x_1242_);
v___x_1244_ = lean_array_uget_borrowed(v_buckets_1230_, v___x_1243_);
v___x_1245_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_1229_, v___x_1244_);
return v___x_1245_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg___boxed(lean_object* v_m_1246_, lean_object* v_a_1247_){
_start:
{
lean_object* v_res_1248_; 
v_res_1248_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_m_1246_, v_a_1247_);
lean_dec_ref(v_a_1247_);
lean_dec_ref(v_m_1246_);
return v_res_1248_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg(lean_object* v_name_1249_, lean_object* v_type_1250_, lean_object* v_val_1251_, lean_object* v_k_1252_, uint8_t v_nondep_1253_, uint8_t v_kind_1254_, uint8_t v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
lean_object* v___x_1263_; lean_object* v___f_1264_; lean_object* v___y_1265_; uint8_t v___y_1266_; 
v___x_1263_ = lean_box(v___y_1255_);
lean_inc(v___y_1257_);
lean_inc_ref(v___y_1256_);
v___f_1264_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1264_, 0, v_k_1252_);
lean_closure_set(v___f_1264_, 1, v___x_1263_);
lean_closure_set(v___f_1264_, 2, v___y_1256_);
lean_closure_set(v___f_1264_, 3, v___y_1257_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1249_, v_type_1250_, v_val_1251_, v___f_1264_, v_nondep_1253_, v_kind_1254_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
v___y_1265_ = _res.v0;
v___y_1266_ = _res.v1;
}
if (v___y_1266_ == 0)
{
struct lean_results_1 _res = {v___y_1265_, v___y_1266_};
return _res;
}
else
{
uint8_t v_tag_1267_; 
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1265_, v_tag_1267_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg___boxed(lean_object* v_name_1268_, lean_object* v_type_1269_, lean_object* v_val_1270_, lean_object* v_k_1271_, lean_object* v_nondep_1272_, lean_object* v_kind_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
uint8_t v_nondep_boxed_1282_; uint8_t v_kind_boxed_1283_; uint8_t v___y_59826__boxed_1284_; lean_object* v_res_1285_; 
v_nondep_boxed_1282_ = lean_unbox(v_nondep_1272_);
v_kind_boxed_1283_ = lean_unbox(v_kind_1273_);
v___y_59826__boxed_1284_ = lean_unbox(v___y_1274_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg(v_name_1268_, v_type_1269_, v_val_1270_, v_k_1271_, v_nondep_boxed_1282_, v_kind_boxed_1283_, v___y_59826__boxed_1284_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec_ref(v___y_1275_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(lean_object* v_msg_1286_){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; 
v___x_1287_ = l_Lean_instInhabitedExpr;
v___x_1288_ = lean_panic_fn_borrowed(v___x_1287_, v_msg_1286_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed(lean_object* v_fvars_1289_, lean_object* v_body_1290_, lean_object* v_x_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
uint8_t v___y_60321__boxed_1300_; lean_object* v_res_1301_; 
v___y_60321__boxed_1300_ = lean_unbox(v___y_1292_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(v_fvars_1289_, v_body_1290_, v_x_1291_, v___y_60321__boxed_1300_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v_res_1301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1301_, 0, _res.v0);
}
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
return v_res_1301_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(lean_object* v_fvars_1302_, lean_object* v_body_1303_, lean_object* v_x_1304_, uint8_t v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v___x_1313_; 
v___x_1313_ = lean_array_push(v_fvars_1302_, v_x_1304_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_1313_, v_body_1303_, v___y_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed(lean_object* v_fvars_1316_, lean_object* v_body_1317_, lean_object* v_x_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
uint8_t v___y_60333__boxed_1327_; lean_object* v_res_1328_; 
v___y_60333__boxed_1327_ = lean_unbox(v___y_1319_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(v_fvars_1316_, v_body_1317_, v_x_1318_, v___y_60333__boxed_1327_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1328_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
return v_res_1328_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(lean_object* v_fvars_1329_, lean_object* v_e_1330_, uint8_t v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_){
_start:
{
if (lean_ptr_tag(v_e_1330_) == 6)
{
lean_object* v_binderName_1339_; lean_object* v_binderType_1340_; lean_object* v_body_1341_; uint8_t v_binderInfo_1342_; lean_object* v___f_1343_; lean_object* v___x_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v_binderName_1339_ = lean_ctor_get(v_e_1330_, 0);
lean_inc(v_binderName_1339_);
v_binderType_1340_ = lean_ctor_get(v_e_1330_, 1);
lean_inc_ref(v_binderType_1340_);
v_body_1341_ = lean_ctor_get(v_e_1330_, 2);
lean_inc_ref(v_body_1341_);
v_binderInfo_1342_ = lean_ctor_get_uint8(v_e_1330_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1330_, 3);
lean_inc_ref(v_fvars_1329_);
v___f_1343_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1343_, 0, v_fvars_1329_);
lean_closure_set(v___f_1343_, 1, v_body_1341_);
v___x_1344_ = lean_expr_instantiate_rev(v_binderType_1340_, v_fvars_1329_);
lean_dec_ref(v_fvars_1329_);
lean_dec_ref(v_binderType_1340_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_1344_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
uint8_t v___x_1347_; 
v___x_1347_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(v_binderName_1339_, v_binderInfo_1342_, v___y_1345_, v___f_1343_, v___x_1347_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
}
else
{
lean_dec_ref(v___f_1343_);
lean_dec(v_binderName_1339_);
struct lean_results_1 _res = {v___y_1345_, v___y_1346_};
return _res;
}
}
else
{
lean_object* v___x_1350_; lean_object* v___y_1351_; uint8_t v___y_1352_; 
v___x_1350_ = lean_expr_instantiate_rev(v_e_1330_, v_fvars_1329_);
lean_dec_ref(v_e_1330_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_1350_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
if (v___y_1352_ == 0)
{
uint8_t v___x_1353_; uint8_t v___x_1354_; uint8_t v___x_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; 
v___x_1353_ = 0;
v___x_1354_ = 1;
v___x_1355_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_1329_, v___y_1351_, v___x_1353_, v___x_1354_, v___x_1353_, v___x_1354_, v___x_1355_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
lean_dec_ref(v_fvars_1329_);
struct lean_results_1 _res = {v___y_1356_, v___y_1357_};
return _res;
}
else
{
lean_dec_ref(v_fvars_1329_);
struct lean_results_1 _res = {v___y_1351_, v___y_1352_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(lean_object* v_e_1358_, uint8_t v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
if (v_a_1359_ == 0)
{
lean_object* v___x_1367_; 
v___x_1367_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_1367_, v_e_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_);
}
else
{
lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1370_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
v___x_1371_ = l_Lean_Meta_Sym_etaReduce(v_e_1358_);
lean_dec_ref(v_e_1358_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_1370_, v___x_1371_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(lean_object* v_fvars_1374_, lean_object* v_body_1375_, lean_object* v_x_1376_, uint8_t v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = lean_array_push(v_fvars_1374_, v_x_1376_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_1385_, v_body_1375_, v___y_1377_, v___y_1378_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed(lean_object* v_fvars_1388_, lean_object* v_body_1389_, lean_object* v_x_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
uint8_t v___y_60345__boxed_1399_; lean_object* v_res_1400_; 
v___y_60345__boxed_1399_ = lean_unbox(v___y_1391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(v_fvars_1388_, v_body_1389_, v_x_1390_, v___y_60345__boxed_1399_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec(v___y_1397_);
lean_dec_ref(v___y_1396_);
lean_dec(v___y_1395_);
lean_dec_ref(v___y_1394_);
lean_dec(v___y_1393_);
lean_dec_ref(v___y_1392_);
return v_res_1400_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(lean_object* v_fvars_1401_, lean_object* v_e_1402_, uint8_t v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_){
_start:
{
if (lean_ptr_tag(v_e_1402_) == 8)
{
lean_object* v_declName_1411_; lean_object* v_type_1412_; lean_object* v_value_1413_; lean_object* v_body_1414_; uint8_t v_nondep_1415_; lean_object* v___f_1416_; lean_object* v___x_1417_; lean_object* v___y_1418_; uint8_t v___y_1419_; 
v_declName_1411_ = lean_ctor_get(v_e_1402_, 0);
lean_inc(v_declName_1411_);
v_type_1412_ = lean_ctor_get(v_e_1402_, 1);
lean_inc_ref(v_type_1412_);
v_value_1413_ = lean_ctor_get(v_e_1402_, 2);
lean_inc_ref(v_value_1413_);
v_body_1414_ = lean_ctor_get(v_e_1402_, 3);
lean_inc_ref(v_body_1414_);
v_nondep_1415_ = lean_ctor_get_uint8(v_e_1402_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1402_, 4);
lean_inc_ref(v_fvars_1401_);
v___f_1416_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1416_, 0, v_fvars_1401_);
lean_closure_set(v___f_1416_, 1, v_body_1414_);
v___x_1417_ = lean_expr_instantiate_rev(v_type_1412_, v_fvars_1401_);
lean_dec_ref(v_type_1412_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_1417_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
lean_object* v___x_1420_; lean_object* v___y_1421_; uint8_t v___y_1422_; 
v___x_1420_ = lean_expr_instantiate_rev(v_value_1413_, v_fvars_1401_);
lean_dec_ref(v_fvars_1401_);
lean_dec_ref(v_value_1413_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_1420_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v___y_1421_ = _res.v0;
v___y_1422_ = _res.v1;
}
if (v___y_1422_ == 0)
{
uint8_t v___x_1423_; 
v___x_1423_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg(v_declName_1411_, v___y_1418_, v___y_1421_, v___f_1416_, v_nondep_1415_, v___x_1423_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
}
else
{
lean_dec(v___y_1418_);
lean_dec_ref(v___f_1416_);
lean_dec(v_declName_1411_);
struct lean_results_1 _res = {v___y_1421_, v___y_1422_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1416_);
lean_dec_ref(v_value_1413_);
lean_dec(v_declName_1411_);
lean_dec_ref(v_fvars_1401_);
struct lean_results_1 _res = {v___y_1418_, v___y_1419_};
return _res;
}
}
else
{
lean_object* v___x_1426_; lean_object* v___y_1427_; uint8_t v___y_1428_; 
v___x_1426_ = lean_expr_instantiate_rev(v_e_1402_, v_fvars_1401_);
lean_dec_ref(v_e_1402_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_1426_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v___y_1427_ = _res.v0;
v___y_1428_ = _res.v1;
}
if (v___y_1428_ == 0)
{
uint8_t v___x_1429_; uint8_t v___x_1430_; uint8_t v___x_1431_; lean_object* v___y_1432_; uint8_t v___y_1433_; 
v___x_1429_ = 1;
v___x_1430_ = 0;
v___x_1431_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_1401_, v___y_1427_, v___x_1429_, v___x_1430_, v___x_1431_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_);
v___y_1432_ = _res.v0;
v___y_1433_ = _res.v1;
}
lean_dec_ref(v_fvars_1401_);
struct lean_results_1 _res = {v___y_1432_, v___y_1433_};
return _res;
}
else
{
lean_dec_ref(v_fvars_1401_);
struct lean_results_1 _res = {v___y_1427_, v___y_1428_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1(void){
_start:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0));
v___x_1438_ = l_Lean_stringToMessageData(v___x_1437_);
return v___x_1438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(lean_object* v_e_1439_, lean_object* v_type_1440_, uint8_t v_report_1441_, uint8_t v_a_1442_, lean_object* v_a_1443_, lean_object* v_a_1444_, lean_object* v_a_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_){
_start:
{
lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v___y_1453_; lean_object* v___y_1454_; lean_object* v___y_1455_; lean_object* v___y_1456_; lean_object* v___y_1474_; uint8_t v___y_1475_; 
lean_inc_ref(v_type_1440_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_1440_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
v___y_1474_ = _res.v0;
v___y_1475_ = _res.v1;
}
if (v___y_1475_ == 0)
{
if (lean_obj_tag(v___y_1474_) == 1)
{
lean_object* v_val_1476_; 
lean_dec_ref(v_type_1440_);
v_val_1476_ = lean_ctor_get(v___y_1474_, 0);
lean_inc(v_val_1476_);
lean_dec_ref_known(v___y_1474_, 1);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_e_1439_, v_val_1476_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
}
else
{
lean_object* v___x_1479_; 
lean_dec(v___y_1474_);
v___x_1479_ = l_Lean_Expr_getAppFn(v_e_1439_);
if (lean_ptr_tag(v___x_1479_) == 4)
{
lean_object* v_declName_1480_; lean_object* v___y_1481_; uint8_t v___y_1482_; 
v_declName_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_declName_1480_);
lean_dec_ref_known(v___x_1479_, 2);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_1480_, v_a_1448_);
v___y_1481_ = _res.v0;
v___y_1482_ = _res.v1;
}
if (v___y_1482_ == 0)
{
if (lean_obj_tag(v___y_1481_) == 1)
{
lean_object* v_val_1483_; uint8_t v___x_1484_; 
v_val_1483_ = lean_ctor_get(v___y_1481_, 0);
lean_inc(v_val_1483_);
lean_dec_ref_known(v___y_1481_, 1);
v___x_1484_ = l_Lean_Expr_isApp(v_e_1439_);
if (v___x_1484_ == 0)
{
lean_dec(v_val_1483_);
v___y_1451_ = v_a_1443_;
v___y_1452_ = v_a_1444_;
v___y_1453_ = v_a_1445_;
v___y_1454_ = v_a_1446_;
v___y_1455_ = v_a_1447_;
v___y_1456_ = v_a_1448_;
goto v___jp_1450_;
}
else
{
uint8_t v_fromClass_1485_; 
v_fromClass_1485_ = lean_ctor_get_uint8(v_val_1483_, sizeof(void*)*3);
lean_dec(v_val_1483_);
if (v_fromClass_1485_ == 0)
{
v___y_1451_ = v_a_1443_;
v___y_1452_ = v_a_1444_;
v___y_1453_ = v_a_1445_;
v___y_1454_ = v_a_1446_;
v___y_1455_ = v_a_1447_;
v___y_1456_ = v_a_1448_;
goto v___jp_1450_;
}
else
{
lean_dec_ref(v_type_1440_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_1439_, v_a_1442_, v_a_1443_, v_a_1444_, v_a_1445_, v_a_1446_, v_a_1447_, v_a_1448_);
}
}
}
else
{
lean_dec(v___y_1481_);
v___y_1451_ = v_a_1443_;
v___y_1452_ = v_a_1444_;
v___y_1453_ = v_a_1445_;
v___y_1454_ = v_a_1446_;
v___y_1455_ = v_a_1447_;
v___y_1456_ = v_a_1448_;
goto v___jp_1450_;
}
}
else
{
uint8_t v_tag_1488_; 
lean_dec_ref(v_type_1440_);
lean_dec_ref(v_e_1439_);
v_tag_1488_ = 1;
struct lean_results_1 _res = {v___y_1481_, v_tag_1488_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1479_);
v___y_1451_ = v_a_1443_;
v___y_1452_ = v_a_1444_;
v___y_1453_ = v_a_1445_;
v___y_1454_ = v_a_1446_;
v___y_1455_ = v_a_1447_;
v___y_1456_ = v_a_1448_;
goto v___jp_1450_;
}
}
}
else
{
uint8_t v_tag_1489_; 
lean_dec_ref(v_type_1440_);
lean_dec_ref(v_e_1439_);
v_tag_1489_ = 1;
struct lean_results_1 _res = {v___y_1474_, v_tag_1489_};
return _res;
}
v___jp_1450_:
{
if (v_report_1441_ == 0)
{
uint8_t v_tag_1457_; 
lean_dec_ref(v_type_1440_);
v_tag_1457_ = 0;
struct lean_results_1 _res = {v_e_1439_, v_tag_1457_};
return _res;
}
else
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___y_1465_; uint8_t v___y_1466_; 
v___x_1458_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1);
lean_inc_ref(v_e_1439_);
v___x_1459_ = l_Lean_indentExpr(v_e_1439_);
v___x_1460_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1460_, 0, v___x_1458_);
lean_ctor_set(v___x_1460_, 1, v___x_1459_);
v___x_1461_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1);
v___x_1462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1460_);
lean_ctor_set(v___x_1462_, 1, v___x_1461_);
v___x_1463_ = l_Lean_indentExpr(v_type_1440_);
v___x_1464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1462_);
lean_ctor_set(v___x_1464_, 1, v___x_1463_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_1451_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
uint8_t v_verbose_1467_; 
v_verbose_1467_ = lean_ctor_get_uint8(v___y_1465_, 0);
lean_dec(v___y_1465_);
if (v_verbose_1467_ == 0)
{
uint8_t v_tag_1468_; 
lean_dec_ref_known(v___x_1464_, 2);
v_tag_1468_ = 0;
struct lean_results_1 _res = {v_e_1439_, v_tag_1468_};
return _res;
}
else
{
lean_object* v___y_1469_; uint8_t v___y_1470_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1464_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
uint8_t v_tag_1471_; 
lean_dec(v___y_1469_);
v_tag_1471_ = 0;
struct lean_results_1 _res = {v_e_1439_, v_tag_1471_};
return _res;
}
else
{
uint8_t v_tag_1472_; 
lean_dec_ref(v_e_1439_);
v_tag_1472_ = 1;
struct lean_results_1 _res = {v___y_1469_, v_tag_1472_};
return _res;
}
}
}
else
{
uint8_t v_tag_1473_; 
lean_dec_ref_known(v___x_1464_, 2);
lean_dec_ref(v_e_1439_);
v_tag_1473_ = 1;
struct lean_results_1 _res = {v___y_1465_, v_tag_1473_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(lean_object* v_ofNat_1490_, lean_object* v_00_u03b1_1491_, lean_object* v_n_1492_, lean_object* v_inst_1493_, uint8_t v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; uint8_t v___x_1506_; 
v___x_1502_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0));
v___x_1503_ = l_Lean_Expr_constLevels_x21(v_ofNat_1490_);
v___x_1504_ = l_Lean_mkConst(v___x_1502_, v___x_1503_);
v___x_1505_ = l_Lean_mkAppB(v___x_1504_, v_00_u03b1_1491_, v_n_1492_);
v___x_1506_ = 1;
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_inst_1493_, v___x_1505_, v___x_1506_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_);
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(lean_object* v_e_1509_, uint8_t v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
if (v_a_1510_ == 0)
{
uint8_t v___x_1518_; 
v___x_1518_ = 1;
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_1509_, v___x_1518_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_);
}
else
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(lean_object* v_e_1523_, uint8_t v_report_1524_, uint8_t v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
lean_object* v___x_1533_; 
lean_inc_ref(v_e_1523_);
v___x_1533_ = lean_infer_type(v_e_1523_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
if (lean_ptr_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; lean_object* v___y_1535_; uint8_t v___y_1536_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc_n(v_a_1534_, 2);
lean_dec_ref_known(v___x_1533_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_1534_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
v___y_1535_ = _res.v0;
v___y_1536_ = _res.v1;
}
if (v___y_1536_ == 0)
{
if (v_a_1525_ == 0)
{
uint8_t v___x_1542_; 
v___x_1542_ = lean_unbox(v___y_1535_);
lean_dec(v___y_1535_);
if (v___x_1542_ == 0)
{
goto v___jp_1537_;
}
else
{
uint8_t v_tag_1543_; 
lean_dec(v_a_1534_);
v_tag_1543_ = 0;
struct lean_results_1 _res = {v_e_1523_, v_tag_1543_};
return _res;
}
}
else
{
lean_dec(v___y_1535_);
goto v___jp_1537_;
}
v___jp_1537_:
{
lean_object* v___y_1538_; uint8_t v___y_1539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v_a_1534_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
v___y_1538_ = _res.v0;
v___y_1539_ = _res.v1;
}
if (v___y_1539_ == 0)
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_e_1523_, v___y_1538_, v_report_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
}
else
{
lean_dec_ref(v_e_1523_);
struct lean_results_1 _res = {v___y_1538_, v___y_1539_};
return _res;
}
}
}
else
{
uint8_t v_tag_1544_; 
lean_dec(v_a_1534_);
lean_dec_ref(v_e_1523_);
v_tag_1544_ = 1;
struct lean_results_1 _res = {v___y_1535_, v_tag_1544_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1523_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1533_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1533_);
lean_dec_ref(v___x_1533_);
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(lean_object* v_e_1545_, uint8_t v_report_1546_, uint8_t v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_){
_start:
{
if (v_a_1547_ == 0)
{
lean_object* v___x_1555_; lean_object* v_canon_1556_; lean_object* v_cache_1557_; lean_object* v___x_1558_; 
v___x_1555_ = lean_st_ref_get(v_a_1549_);
v_canon_1556_ = lean_ctor_get(v___x_1555_, 11);
lean_inc_ref(v_canon_1556_);
lean_dec(v___x_1555_);
v_cache_1557_ = lean_ctor_get(v_canon_1556_, 0);
lean_inc_ref(v_cache_1557_);
lean_dec_ref(v_canon_1556_);
v___x_1558_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_1557_, v_e_1545_);
lean_dec_ref(v_cache_1557_);
if (lean_obj_tag(v___x_1558_) == 1)
{
lean_object* v_val_1559_; uint8_t v_tag_1560_; 
lean_dec_ref(v_e_1545_);
v_val_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_val_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v_tag_1560_ = 0;
struct lean_results_1 _res = {v_val_1559_, v_tag_1560_};
return _res;
}
else
{
lean_object* v___y_1561_; uint8_t v___y_1562_; 
lean_dec(v___x_1558_);
lean_inc_ref(v_e_1545_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_1545_, v_report_1546_, v_a_1547_, v_a_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_);
v___y_1561_ = _res.v0;
v___y_1562_ = _res.v1;
}
if (v___y_1562_ == 0)
{
lean_object* v___x_1563_; lean_object* v_canon_1564_; lean_object* v_share_1565_; lean_object* v_maxFVar_1566_; lean_object* v_proofInstInfo_1567_; lean_object* v_proofInstInfoFVar_1568_; lean_object* v_letValue_1569_; lean_object* v_inferType_1570_; lean_object* v_getLevel_1571_; lean_object* v_congrInfo_1572_; lean_object* v_defEqI_1573_; lean_object* v_extensions_1574_; lean_object* v_issues_1575_; lean_object* v_instanceOverrides_1576_; uint8_t v_debug_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1596_; 
v___x_1563_ = lean_st_ref_take(v_a_1549_);
v_canon_1564_ = lean_ctor_get(v___x_1563_, 11);
v_share_1565_ = lean_ctor_get(v___x_1563_, 0);
v_maxFVar_1566_ = lean_ctor_get(v___x_1563_, 1);
v_proofInstInfo_1567_ = lean_ctor_get(v___x_1563_, 2);
v_proofInstInfoFVar_1568_ = lean_ctor_get(v___x_1563_, 3);
v_letValue_1569_ = lean_ctor_get(v___x_1563_, 4);
v_inferType_1570_ = lean_ctor_get(v___x_1563_, 5);
v_getLevel_1571_ = lean_ctor_get(v___x_1563_, 6);
v_congrInfo_1572_ = lean_ctor_get(v___x_1563_, 7);
v_defEqI_1573_ = lean_ctor_get(v___x_1563_, 8);
v_extensions_1574_ = lean_ctor_get(v___x_1563_, 9);
v_issues_1575_ = lean_ctor_get(v___x_1563_, 10);
v_instanceOverrides_1576_ = lean_ctor_get(v___x_1563_, 12);
v_debug_1577_ = lean_ctor_get_uint8(v___x_1563_, sizeof(void*)*13);
v_isSharedCheck_1596_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1596_ == 0)
{
v___x_1579_ = v___x_1563_;
v_isShared_1580_ = v_isSharedCheck_1596_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_instanceOverrides_1576_);
lean_inc(v_canon_1564_);
lean_inc(v_issues_1575_);
lean_inc(v_extensions_1574_);
lean_inc(v_defEqI_1573_);
lean_inc(v_congrInfo_1572_);
lean_inc(v_getLevel_1571_);
lean_inc(v_inferType_1570_);
lean_inc(v_letValue_1569_);
lean_inc(v_proofInstInfoFVar_1568_);
lean_inc(v_proofInstInfo_1567_);
lean_inc(v_maxFVar_1566_);
lean_inc(v_share_1565_);
lean_dec(v___x_1563_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1596_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v_cache_1581_; lean_object* v_cacheInType_1582_; lean_object* v___x_1584_; uint8_t v_isShared_1585_; uint8_t v_isSharedCheck_1595_; 
v_cache_1581_ = lean_ctor_get(v_canon_1564_, 0);
v_cacheInType_1582_ = lean_ctor_get(v_canon_1564_, 1);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_canon_1564_);
if (v_isSharedCheck_1595_ == 0)
{
v___x_1584_ = v_canon_1564_;
v_isShared_1585_ = v_isSharedCheck_1595_;
goto v_resetjp_1583_;
}
else
{
lean_inc(v_cacheInType_1582_);
lean_inc(v_cache_1581_);
lean_dec(v_canon_1564_);
v___x_1584_ = lean_box(0);
v_isShared_1585_ = v_isSharedCheck_1595_;
goto v_resetjp_1583_;
}
v_resetjp_1583_:
{
lean_object* v___x_1586_; lean_object* v___x_1588_; 
lean_inc(v___y_1561_);
v___x_1586_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_1581_, v_e_1545_, v___y_1561_);
if (v_isShared_1585_ == 0)
{
lean_ctor_set(v___x_1584_, 0, v___x_1586_);
v___x_1588_ = v___x_1584_;
goto v_reusejp_1587_;
}
else
{
lean_object* v_reuseFailAlloc_1594_; 
v_reuseFailAlloc_1594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1594_, 0, v___x_1586_);
lean_ctor_set(v_reuseFailAlloc_1594_, 1, v_cacheInType_1582_);
v___x_1588_ = v_reuseFailAlloc_1594_;
goto v_reusejp_1587_;
}
v_reusejp_1587_:
{
lean_object* v___x_1590_; 
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 11, v___x_1588_);
v___x_1590_ = v___x_1579_;
goto v_reusejp_1589_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_share_1565_);
lean_ctor_set(v_reuseFailAlloc_1593_, 1, v_maxFVar_1566_);
lean_ctor_set(v_reuseFailAlloc_1593_, 2, v_proofInstInfo_1567_);
lean_ctor_set(v_reuseFailAlloc_1593_, 3, v_proofInstInfoFVar_1568_);
lean_ctor_set(v_reuseFailAlloc_1593_, 4, v_letValue_1569_);
lean_ctor_set(v_reuseFailAlloc_1593_, 5, v_inferType_1570_);
lean_ctor_set(v_reuseFailAlloc_1593_, 6, v_getLevel_1571_);
lean_ctor_set(v_reuseFailAlloc_1593_, 7, v_congrInfo_1572_);
lean_ctor_set(v_reuseFailAlloc_1593_, 8, v_defEqI_1573_);
lean_ctor_set(v_reuseFailAlloc_1593_, 9, v_extensions_1574_);
lean_ctor_set(v_reuseFailAlloc_1593_, 10, v_issues_1575_);
lean_ctor_set(v_reuseFailAlloc_1593_, 11, v___x_1588_);
lean_ctor_set(v_reuseFailAlloc_1593_, 12, v_instanceOverrides_1576_);
lean_ctor_set_uint8(v_reuseFailAlloc_1593_, sizeof(void*)*13, v_debug_1577_);
v___x_1590_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1589_;
}
v_reusejp_1589_:
{
lean_object* v___x_1591_; uint8_t v_tag_1592_; 
v___x_1591_ = lean_st_ref_put(v_a_1549_, v___x_1590_);
v_tag_1592_ = 0;
struct lean_results_1 _res = {v___y_1561_, v_tag_1592_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1545_);
struct lean_results_1 _res = {v___y_1561_, v___y_1562_};
return _res;
}
}
}
else
{
lean_object* v___x_1597_; lean_object* v_canon_1598_; lean_object* v_cacheInType_1599_; lean_object* v___x_1600_; 
v___x_1597_ = lean_st_ref_get(v_a_1549_);
v_canon_1598_ = lean_ctor_get(v___x_1597_, 11);
lean_inc_ref(v_canon_1598_);
lean_dec(v___x_1597_);
v_cacheInType_1599_ = lean_ctor_get(v_canon_1598_, 1);
lean_inc_ref(v_cacheInType_1599_);
lean_dec_ref(v_canon_1598_);
v___x_1600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_1599_, v_e_1545_);
lean_dec_ref(v_cacheInType_1599_);
if (lean_obj_tag(v___x_1600_) == 1)
{
lean_object* v_val_1601_; uint8_t v_tag_1602_; 
lean_dec_ref(v_e_1545_);
v_val_1601_ = lean_ctor_get(v___x_1600_, 0);
lean_inc(v_val_1601_);
lean_dec_ref_known(v___x_1600_, 1);
v_tag_1602_ = 0;
struct lean_results_1 _res = {v_val_1601_, v_tag_1602_};
return _res;
}
else
{
lean_object* v___y_1603_; uint8_t v___y_1604_; 
lean_dec(v___x_1600_);
lean_inc_ref(v_e_1545_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_1545_, v_report_1546_, v_a_1547_, v_a_1548_, v_a_1549_, v_a_1550_, v_a_1551_, v_a_1552_, v_a_1553_);
v___y_1603_ = _res.v0;
v___y_1604_ = _res.v1;
}
if (v___y_1604_ == 0)
{
lean_object* v___x_1605_; lean_object* v_canon_1606_; lean_object* v_share_1607_; lean_object* v_maxFVar_1608_; lean_object* v_proofInstInfo_1609_; lean_object* v_proofInstInfoFVar_1610_; lean_object* v_letValue_1611_; lean_object* v_inferType_1612_; lean_object* v_getLevel_1613_; lean_object* v_congrInfo_1614_; lean_object* v_defEqI_1615_; lean_object* v_extensions_1616_; lean_object* v_issues_1617_; lean_object* v_instanceOverrides_1618_; uint8_t v_debug_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1638_; 
v___x_1605_ = lean_st_ref_take(v_a_1549_);
v_canon_1606_ = lean_ctor_get(v___x_1605_, 11);
v_share_1607_ = lean_ctor_get(v___x_1605_, 0);
v_maxFVar_1608_ = lean_ctor_get(v___x_1605_, 1);
v_proofInstInfo_1609_ = lean_ctor_get(v___x_1605_, 2);
v_proofInstInfoFVar_1610_ = lean_ctor_get(v___x_1605_, 3);
v_letValue_1611_ = lean_ctor_get(v___x_1605_, 4);
v_inferType_1612_ = lean_ctor_get(v___x_1605_, 5);
v_getLevel_1613_ = lean_ctor_get(v___x_1605_, 6);
v_congrInfo_1614_ = lean_ctor_get(v___x_1605_, 7);
v_defEqI_1615_ = lean_ctor_get(v___x_1605_, 8);
v_extensions_1616_ = lean_ctor_get(v___x_1605_, 9);
v_issues_1617_ = lean_ctor_get(v___x_1605_, 10);
v_instanceOverrides_1618_ = lean_ctor_get(v___x_1605_, 12);
v_debug_1619_ = lean_ctor_get_uint8(v___x_1605_, sizeof(void*)*13);
v_isSharedCheck_1638_ = !lean_is_exclusive(v___x_1605_);
if (v_isSharedCheck_1638_ == 0)
{
v___x_1621_ = v___x_1605_;
v_isShared_1622_ = v_isSharedCheck_1638_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_instanceOverrides_1618_);
lean_inc(v_canon_1606_);
lean_inc(v_issues_1617_);
lean_inc(v_extensions_1616_);
lean_inc(v_defEqI_1615_);
lean_inc(v_congrInfo_1614_);
lean_inc(v_getLevel_1613_);
lean_inc(v_inferType_1612_);
lean_inc(v_letValue_1611_);
lean_inc(v_proofInstInfoFVar_1610_);
lean_inc(v_proofInstInfo_1609_);
lean_inc(v_maxFVar_1608_);
lean_inc(v_share_1607_);
lean_dec(v___x_1605_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1638_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v_cache_1623_; lean_object* v_cacheInType_1624_; lean_object* v___x_1626_; uint8_t v_isShared_1627_; uint8_t v_isSharedCheck_1637_; 
v_cache_1623_ = lean_ctor_get(v_canon_1606_, 0);
v_cacheInType_1624_ = lean_ctor_get(v_canon_1606_, 1);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_canon_1606_);
if (v_isSharedCheck_1637_ == 0)
{
v___x_1626_ = v_canon_1606_;
v_isShared_1627_ = v_isSharedCheck_1637_;
goto v_resetjp_1625_;
}
else
{
lean_inc(v_cacheInType_1624_);
lean_inc(v_cache_1623_);
lean_dec(v_canon_1606_);
v___x_1626_ = lean_box(0);
v_isShared_1627_ = v_isSharedCheck_1637_;
goto v_resetjp_1625_;
}
v_resetjp_1625_:
{
lean_object* v___x_1628_; lean_object* v___x_1630_; 
lean_inc(v___y_1603_);
v___x_1628_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_1624_, v_e_1545_, v___y_1603_);
if (v_isShared_1627_ == 0)
{
lean_ctor_set(v___x_1626_, 1, v___x_1628_);
v___x_1630_ = v___x_1626_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_cache_1623_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
lean_object* v___x_1632_; 
if (v_isShared_1622_ == 0)
{
lean_ctor_set(v___x_1621_, 11, v___x_1630_);
v___x_1632_ = v___x_1621_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_share_1607_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v_maxFVar_1608_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_proofInstInfo_1609_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_proofInstInfoFVar_1610_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_letValue_1611_);
lean_ctor_set(v_reuseFailAlloc_1635_, 5, v_inferType_1612_);
lean_ctor_set(v_reuseFailAlloc_1635_, 6, v_getLevel_1613_);
lean_ctor_set(v_reuseFailAlloc_1635_, 7, v_congrInfo_1614_);
lean_ctor_set(v_reuseFailAlloc_1635_, 8, v_defEqI_1615_);
lean_ctor_set(v_reuseFailAlloc_1635_, 9, v_extensions_1616_);
lean_ctor_set(v_reuseFailAlloc_1635_, 10, v_issues_1617_);
lean_ctor_set(v_reuseFailAlloc_1635_, 11, v___x_1630_);
lean_ctor_set(v_reuseFailAlloc_1635_, 12, v_instanceOverrides_1618_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*13, v_debug_1619_);
v___x_1632_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
lean_object* v___x_1633_; uint8_t v_tag_1634_; 
v___x_1633_ = lean_st_ref_put(v_a_1549_, v___x_1632_);
v_tag_1634_ = 0;
struct lean_results_1 _res = {v___y_1603_, v_tag_1634_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1545_);
struct lean_results_1 _res = {v___y_1603_, v___y_1604_};
return _res;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2(void){
_start:
{
lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1653_ = lean_box(0);
v___x_1654_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__1));
v___x_1655_ = l_Lean_mkConst(v___x_1654_, v___x_1653_);
return v___x_1655_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(lean_object* v_g_1656_, lean_object* v_prop_1657_, lean_object* v_inst_1658_, lean_object* v_e_1659_, uint8_t v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_){
_start:
{
lean_object* v___y_1668_; uint8_t v___y_1669_; 
lean_inc_ref(v_prop_1657_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_1657_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v___y_1668_ = _res.v0;
v___y_1669_ = _res.v1;
}
if (v___y_1669_ == 0)
{
lean_object* v___y_1671_; lean_object* v___x_1674_; lean_object* v___x_1675_; 
v___x_1674_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2);
lean_inc(v___y_1668_);
v___x_1675_ = l_Lean_Expr_app___override(v___x_1674_, v___y_1668_);
if (v_a_1660_ == 0)
{
lean_object* v___y_1676_; uint8_t v___y_1677_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1675_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v___y_1676_ = _res.v0;
v___y_1677_ = _res.v1;
}
if (v___y_1677_ == 0)
{
lean_object* v___y_1679_; 
if (!lean_is_scalar(v___y_1676_))
{
lean_object* v_val_1689_; 
v_val_1689_ = lean_ctor_get(v___y_1676_, 0);
lean_inc(v_val_1689_);
lean_dec_ref_known(v___y_1676_, 1);
v___y_1679_ = v_val_1689_;
goto v___jp_1678_;
}
else
{
lean_inc_ref(v_inst_1658_);
v___y_1679_ = v_inst_1658_;
goto v___jp_1678_;
}
v___jp_1678_:
{
lean_object* v___y_1680_; uint8_t v___y_1681_; 
lean_inc_ref(v_inst_1658_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_inst_1658_, v___y_1679_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
size_t v___x_1682_; size_t v___x_1683_; uint8_t v___x_1684_; 
v___x_1682_ = lean_ptr_addr(v_prop_1657_);
lean_dec_ref(v_prop_1657_);
v___x_1683_ = lean_ptr_addr(v___y_1668_);
v___x_1684_ = lean_usize_dec_eq(v___x_1682_, v___x_1683_);
if (v___x_1684_ == 0)
{
lean_dec_ref(v_e_1659_);
lean_dec_ref(v_inst_1658_);
v___y_1671_ = v___y_1680_;
goto v___jp_1670_;
}
else
{
size_t v___x_1685_; size_t v___x_1686_; uint8_t v___x_1687_; 
v___x_1685_ = lean_ptr_addr(v_inst_1658_);
lean_dec_ref(v_inst_1658_);
v___x_1686_ = lean_ptr_addr(v___y_1680_);
v___x_1687_ = lean_usize_dec_eq(v___x_1685_, v___x_1686_);
if (v___x_1687_ == 0)
{
lean_dec_ref(v_e_1659_);
v___y_1671_ = v___y_1680_;
goto v___jp_1670_;
}
else
{
uint8_t v_tag_1688_; 
lean_dec(v___y_1680_);
lean_dec(v___y_1668_);
lean_dec_ref(v_g_1656_);
v_tag_1688_ = 0;
struct lean_results_1 _res = {v_e_1659_, v_tag_1688_};
return _res;
}
}
}
else
{
lean_dec(v___y_1668_);
lean_dec_ref(v_e_1659_);
lean_dec_ref(v_inst_1658_);
lean_dec_ref(v_prop_1657_);
lean_dec_ref(v_g_1656_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
}
else
{
uint8_t v_tag_1690_; 
lean_dec(v___y_1668_);
lean_dec_ref(v_e_1659_);
lean_dec_ref(v_inst_1658_);
lean_dec_ref(v_prop_1657_);
lean_dec_ref(v_g_1656_);
v_tag_1690_ = 1;
struct lean_results_1 _res = {v___y_1676_, v_tag_1690_};
return _res;
}
}
else
{
uint8_t v___x_1691_; 
lean_dec(v___y_1668_);
lean_dec_ref(v_e_1659_);
lean_dec_ref(v_prop_1657_);
lean_dec_ref(v_g_1656_);
v___x_1691_ = 0;
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_inst_1658_, v___x_1675_, v___x_1691_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_);
}
v___jp_1670_:
{
lean_object* v___x_1672_; uint8_t v_tag_1673_; 
v___x_1672_ = l_Lean_mkAppB(v_g_1656_, v___y_1668_, v___y_1671_);
v_tag_1673_ = 0;
struct lean_results_1 _res = {v___x_1672_, v_tag_1673_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1659_);
lean_dec_ref(v_inst_1658_);
lean_dec_ref(v_prop_1657_);
lean_dec_ref(v_g_1656_);
struct lean_results_1 _res = {v___y_1668_, v___y_1669_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(lean_object* v_g_1694_, lean_object* v_prop_1695_, lean_object* v_h_1696_, lean_object* v_e_1697_, uint8_t v_a_1698_, lean_object* v_a_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_){
_start:
{
if (v_a_1698_ == 0)
{
lean_object* v___x_1706_; lean_object* v_canon_1707_; lean_object* v_cache_1708_; lean_object* v___x_1709_; 
v___x_1706_ = lean_st_ref_get(v_a_1700_);
v_canon_1707_ = lean_ctor_get(v___x_1706_, 11);
lean_inc_ref(v_canon_1707_);
lean_dec(v___x_1706_);
v_cache_1708_ = lean_ctor_get(v_canon_1707_, 0);
lean_inc_ref(v_cache_1708_);
lean_dec_ref(v_canon_1707_);
v___x_1709_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_1708_, v_e_1697_);
lean_dec_ref(v_cache_1708_);
if (lean_obj_tag(v___x_1709_) == 1)
{
lean_object* v_val_1710_; uint8_t v_tag_1711_; 
lean_dec_ref(v_e_1697_);
lean_dec_ref(v_h_1696_);
lean_dec_ref(v_prop_1695_);
lean_dec_ref(v_g_1694_);
v_val_1710_ = lean_ctor_get(v___x_1709_, 0);
lean_inc(v_val_1710_);
lean_dec_ref_known(v___x_1709_, 1);
v_tag_1711_ = 0;
struct lean_results_1 _res = {v_val_1710_, v_tag_1711_};
return _res;
}
else
{
lean_object* v___y_1712_; uint8_t v___y_1713_; 
lean_dec(v___x_1709_);
lean_inc_ref(v_e_1697_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_1694_, v_prop_1695_, v_h_1696_, v_e_1697_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_);
v___y_1712_ = _res.v0;
v___y_1713_ = _res.v1;
}
if (v___y_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v_canon_1715_; lean_object* v_share_1716_; lean_object* v_maxFVar_1717_; lean_object* v_proofInstInfo_1718_; lean_object* v_proofInstInfoFVar_1719_; lean_object* v_letValue_1720_; lean_object* v_inferType_1721_; lean_object* v_getLevel_1722_; lean_object* v_congrInfo_1723_; lean_object* v_defEqI_1724_; lean_object* v_extensions_1725_; lean_object* v_issues_1726_; lean_object* v_instanceOverrides_1727_; uint8_t v_debug_1728_; lean_object* v___x_1730_; uint8_t v_isShared_1731_; uint8_t v_isSharedCheck_1747_; 
v___x_1714_ = lean_st_ref_take(v_a_1700_);
v_canon_1715_ = lean_ctor_get(v___x_1714_, 11);
v_share_1716_ = lean_ctor_get(v___x_1714_, 0);
v_maxFVar_1717_ = lean_ctor_get(v___x_1714_, 1);
v_proofInstInfo_1718_ = lean_ctor_get(v___x_1714_, 2);
v_proofInstInfoFVar_1719_ = lean_ctor_get(v___x_1714_, 3);
v_letValue_1720_ = lean_ctor_get(v___x_1714_, 4);
v_inferType_1721_ = lean_ctor_get(v___x_1714_, 5);
v_getLevel_1722_ = lean_ctor_get(v___x_1714_, 6);
v_congrInfo_1723_ = lean_ctor_get(v___x_1714_, 7);
v_defEqI_1724_ = lean_ctor_get(v___x_1714_, 8);
v_extensions_1725_ = lean_ctor_get(v___x_1714_, 9);
v_issues_1726_ = lean_ctor_get(v___x_1714_, 10);
v_instanceOverrides_1727_ = lean_ctor_get(v___x_1714_, 12);
v_debug_1728_ = lean_ctor_get_uint8(v___x_1714_, sizeof(void*)*13);
v_isSharedCheck_1747_ = !lean_is_exclusive(v___x_1714_);
if (v_isSharedCheck_1747_ == 0)
{
v___x_1730_ = v___x_1714_;
v_isShared_1731_ = v_isSharedCheck_1747_;
goto v_resetjp_1729_;
}
else
{
lean_inc(v_instanceOverrides_1727_);
lean_inc(v_canon_1715_);
lean_inc(v_issues_1726_);
lean_inc(v_extensions_1725_);
lean_inc(v_defEqI_1724_);
lean_inc(v_congrInfo_1723_);
lean_inc(v_getLevel_1722_);
lean_inc(v_inferType_1721_);
lean_inc(v_letValue_1720_);
lean_inc(v_proofInstInfoFVar_1719_);
lean_inc(v_proofInstInfo_1718_);
lean_inc(v_maxFVar_1717_);
lean_inc(v_share_1716_);
lean_dec(v___x_1714_);
v___x_1730_ = lean_box(0);
v_isShared_1731_ = v_isSharedCheck_1747_;
goto v_resetjp_1729_;
}
v_resetjp_1729_:
{
lean_object* v_cache_1732_; lean_object* v_cacheInType_1733_; lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1746_; 
v_cache_1732_ = lean_ctor_get(v_canon_1715_, 0);
v_cacheInType_1733_ = lean_ctor_get(v_canon_1715_, 1);
v_isSharedCheck_1746_ = !lean_is_exclusive(v_canon_1715_);
if (v_isSharedCheck_1746_ == 0)
{
v___x_1735_ = v_canon_1715_;
v_isShared_1736_ = v_isSharedCheck_1746_;
goto v_resetjp_1734_;
}
else
{
lean_inc(v_cacheInType_1733_);
lean_inc(v_cache_1732_);
lean_dec(v_canon_1715_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1746_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v___x_1737_; lean_object* v___x_1739_; 
lean_inc(v___y_1712_);
v___x_1737_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_1732_, v_e_1697_, v___y_1712_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 0, v___x_1737_);
v___x_1739_ = v___x_1735_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1745_; 
v_reuseFailAlloc_1745_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1745_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1745_, 1, v_cacheInType_1733_);
v___x_1739_ = v_reuseFailAlloc_1745_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1741_; 
if (v_isShared_1731_ == 0)
{
lean_ctor_set(v___x_1730_, 11, v___x_1739_);
v___x_1741_ = v___x_1730_;
goto v_reusejp_1740_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v_share_1716_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v_maxFVar_1717_);
lean_ctor_set(v_reuseFailAlloc_1744_, 2, v_proofInstInfo_1718_);
lean_ctor_set(v_reuseFailAlloc_1744_, 3, v_proofInstInfoFVar_1719_);
lean_ctor_set(v_reuseFailAlloc_1744_, 4, v_letValue_1720_);
lean_ctor_set(v_reuseFailAlloc_1744_, 5, v_inferType_1721_);
lean_ctor_set(v_reuseFailAlloc_1744_, 6, v_getLevel_1722_);
lean_ctor_set(v_reuseFailAlloc_1744_, 7, v_congrInfo_1723_);
lean_ctor_set(v_reuseFailAlloc_1744_, 8, v_defEqI_1724_);
lean_ctor_set(v_reuseFailAlloc_1744_, 9, v_extensions_1725_);
lean_ctor_set(v_reuseFailAlloc_1744_, 10, v_issues_1726_);
lean_ctor_set(v_reuseFailAlloc_1744_, 11, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1744_, 12, v_instanceOverrides_1727_);
lean_ctor_set_uint8(v_reuseFailAlloc_1744_, sizeof(void*)*13, v_debug_1728_);
v___x_1741_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1740_;
}
v_reusejp_1740_:
{
lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v___x_1742_ = lean_st_ref_put(v_a_1700_, v___x_1741_);
v_tag_1743_ = 0;
struct lean_results_1 _res = {v___y_1712_, v_tag_1743_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1697_);
struct lean_results_1 _res = {v___y_1712_, v___y_1713_};
return _res;
}
}
}
else
{
lean_object* v___x_1748_; lean_object* v_canon_1749_; lean_object* v_cacheInType_1750_; lean_object* v___x_1751_; 
v___x_1748_ = lean_st_ref_get(v_a_1700_);
v_canon_1749_ = lean_ctor_get(v___x_1748_, 11);
lean_inc_ref(v_canon_1749_);
lean_dec(v___x_1748_);
v_cacheInType_1750_ = lean_ctor_get(v_canon_1749_, 1);
lean_inc_ref(v_cacheInType_1750_);
lean_dec_ref(v_canon_1749_);
v___x_1751_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_1750_, v_e_1697_);
lean_dec_ref(v_cacheInType_1750_);
if (lean_obj_tag(v___x_1751_) == 1)
{
lean_object* v_val_1752_; uint8_t v_tag_1753_; 
lean_dec_ref(v_e_1697_);
lean_dec_ref(v_h_1696_);
lean_dec_ref(v_prop_1695_);
lean_dec_ref(v_g_1694_);
v_val_1752_ = lean_ctor_get(v___x_1751_, 0);
lean_inc(v_val_1752_);
lean_dec_ref_known(v___x_1751_, 1);
v_tag_1753_ = 0;
struct lean_results_1 _res = {v_val_1752_, v_tag_1753_};
return _res;
}
else
{
lean_object* v___y_1754_; uint8_t v___y_1755_; 
lean_dec(v___x_1751_);
lean_inc_ref(v_e_1697_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_1694_, v_prop_1695_, v_h_1696_, v_e_1697_, v_a_1698_, v_a_1699_, v_a_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_object* v___x_1756_; lean_object* v_canon_1757_; lean_object* v_share_1758_; lean_object* v_maxFVar_1759_; lean_object* v_proofInstInfo_1760_; lean_object* v_proofInstInfoFVar_1761_; lean_object* v_letValue_1762_; lean_object* v_inferType_1763_; lean_object* v_getLevel_1764_; lean_object* v_congrInfo_1765_; lean_object* v_defEqI_1766_; lean_object* v_extensions_1767_; lean_object* v_issues_1768_; lean_object* v_instanceOverrides_1769_; uint8_t v_debug_1770_; lean_object* v___x_1772_; uint8_t v_isShared_1773_; uint8_t v_isSharedCheck_1789_; 
v___x_1756_ = lean_st_ref_take(v_a_1700_);
v_canon_1757_ = lean_ctor_get(v___x_1756_, 11);
v_share_1758_ = lean_ctor_get(v___x_1756_, 0);
v_maxFVar_1759_ = lean_ctor_get(v___x_1756_, 1);
v_proofInstInfo_1760_ = lean_ctor_get(v___x_1756_, 2);
v_proofInstInfoFVar_1761_ = lean_ctor_get(v___x_1756_, 3);
v_letValue_1762_ = lean_ctor_get(v___x_1756_, 4);
v_inferType_1763_ = lean_ctor_get(v___x_1756_, 5);
v_getLevel_1764_ = lean_ctor_get(v___x_1756_, 6);
v_congrInfo_1765_ = lean_ctor_get(v___x_1756_, 7);
v_defEqI_1766_ = lean_ctor_get(v___x_1756_, 8);
v_extensions_1767_ = lean_ctor_get(v___x_1756_, 9);
v_issues_1768_ = lean_ctor_get(v___x_1756_, 10);
v_instanceOverrides_1769_ = lean_ctor_get(v___x_1756_, 12);
v_debug_1770_ = lean_ctor_get_uint8(v___x_1756_, sizeof(void*)*13);
v_isSharedCheck_1789_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1772_ = v___x_1756_;
v_isShared_1773_ = v_isSharedCheck_1789_;
goto v_resetjp_1771_;
}
else
{
lean_inc(v_instanceOverrides_1769_);
lean_inc(v_canon_1757_);
lean_inc(v_issues_1768_);
lean_inc(v_extensions_1767_);
lean_inc(v_defEqI_1766_);
lean_inc(v_congrInfo_1765_);
lean_inc(v_getLevel_1764_);
lean_inc(v_inferType_1763_);
lean_inc(v_letValue_1762_);
lean_inc(v_proofInstInfoFVar_1761_);
lean_inc(v_proofInstInfo_1760_);
lean_inc(v_maxFVar_1759_);
lean_inc(v_share_1758_);
lean_dec(v___x_1756_);
v___x_1772_ = lean_box(0);
v_isShared_1773_ = v_isSharedCheck_1789_;
goto v_resetjp_1771_;
}
v_resetjp_1771_:
{
lean_object* v_cache_1774_; lean_object* v_cacheInType_1775_; lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1788_; 
v_cache_1774_ = lean_ctor_get(v_canon_1757_, 0);
v_cacheInType_1775_ = lean_ctor_get(v_canon_1757_, 1);
v_isSharedCheck_1788_ = !lean_is_exclusive(v_canon_1757_);
if (v_isSharedCheck_1788_ == 0)
{
v___x_1777_ = v_canon_1757_;
v_isShared_1778_ = v_isSharedCheck_1788_;
goto v_resetjp_1776_;
}
else
{
lean_inc(v_cacheInType_1775_);
lean_inc(v_cache_1774_);
lean_dec(v_canon_1757_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1788_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1779_; lean_object* v___x_1781_; 
lean_inc(v___y_1754_);
v___x_1779_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_1775_, v_e_1697_, v___y_1754_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 1, v___x_1779_);
v___x_1781_ = v___x_1777_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_cache_1774_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v___x_1779_);
v___x_1781_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1783_; 
if (v_isShared_1773_ == 0)
{
lean_ctor_set(v___x_1772_, 11, v___x_1781_);
v___x_1783_ = v___x_1772_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v_share_1758_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_maxFVar_1759_);
lean_ctor_set(v_reuseFailAlloc_1786_, 2, v_proofInstInfo_1760_);
lean_ctor_set(v_reuseFailAlloc_1786_, 3, v_proofInstInfoFVar_1761_);
lean_ctor_set(v_reuseFailAlloc_1786_, 4, v_letValue_1762_);
lean_ctor_set(v_reuseFailAlloc_1786_, 5, v_inferType_1763_);
lean_ctor_set(v_reuseFailAlloc_1786_, 6, v_getLevel_1764_);
lean_ctor_set(v_reuseFailAlloc_1786_, 7, v_congrInfo_1765_);
lean_ctor_set(v_reuseFailAlloc_1786_, 8, v_defEqI_1766_);
lean_ctor_set(v_reuseFailAlloc_1786_, 9, v_extensions_1767_);
lean_ctor_set(v_reuseFailAlloc_1786_, 10, v_issues_1768_);
lean_ctor_set(v_reuseFailAlloc_1786_, 11, v___x_1781_);
lean_ctor_set(v_reuseFailAlloc_1786_, 12, v_instanceOverrides_1769_);
lean_ctor_set_uint8(v_reuseFailAlloc_1786_, sizeof(void*)*13, v_debug_1770_);
v___x_1783_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
lean_object* v___x_1784_; uint8_t v_tag_1785_; 
v___x_1784_ = lean_st_ref_put(v_a_1700_, v___x_1783_);
v_tag_1785_ = 0;
struct lean_results_1 _res = {v___y_1754_, v_tag_1785_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1697_);
struct lean_results_1 _res = {v___y_1754_, v___y_1755_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(lean_object* v_g_1790_, lean_object* v_prop_1791_, lean_object* v_h_1792_, lean_object* v_e_1793_, uint8_t v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_){
_start:
{
lean_object* v_a_1803_; 
if (v_a_1794_ == 0)
{
lean_object* v___x_1838_; lean_object* v_canon_1839_; lean_object* v_cache_1840_; lean_object* v___x_1841_; 
v___x_1838_ = lean_st_ref_get(v_a_1796_);
v_canon_1839_ = lean_ctor_get(v___x_1838_, 11);
lean_inc_ref(v_canon_1839_);
lean_dec(v___x_1838_);
v_cache_1840_ = lean_ctor_get(v_canon_1839_, 0);
lean_inc_ref(v_cache_1840_);
lean_dec_ref(v_canon_1839_);
v___x_1841_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_1840_, v_e_1793_);
lean_dec_ref(v_cache_1840_);
if (lean_obj_tag(v___x_1841_) == 1)
{
lean_object* v_val_1842_; uint8_t v_tag_1843_; 
lean_dec_ref(v_e_1793_);
lean_dec_ref(v_h_1792_);
lean_dec_ref(v_prop_1791_);
lean_dec_ref(v_g_1790_);
v_val_1842_ = lean_ctor_get(v___x_1841_, 0);
lean_inc(v_val_1842_);
lean_dec_ref_known(v___x_1841_, 1);
v_tag_1843_ = 0;
struct lean_results_1 _res = {v_val_1842_, v_tag_1843_};
return _res;
}
else
{
lean_object* v___y_1844_; uint8_t v___y_1845_; 
lean_dec(v___x_1841_);
lean_inc_ref(v_prop_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_1791_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
lean_object* v___y_1846_; uint8_t v___y_1847_; 
lean_inc(v___y_1844_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___y_1844_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
lean_object* v___y_1849_; lean_object* v___y_1852_; 
if (!lean_is_scalar(v___y_1846_))
{
lean_object* v_val_1859_; 
v_val_1859_ = lean_ctor_get(v___y_1846_, 0);
lean_inc(v_val_1859_);
lean_dec_ref_known(v___y_1846_, 1);
v___y_1852_ = v_val_1859_;
goto v___jp_1851_;
}
else
{
lean_inc_ref(v_h_1792_);
v___y_1852_ = v_h_1792_;
goto v___jp_1851_;
}
v___jp_1848_:
{
lean_object* v___x_1850_; 
v___x_1850_ = l_Lean_mkAppB(v_g_1790_, v___y_1844_, v___y_1849_);
v_a_1803_ = v___x_1850_;
goto v___jp_1802_;
}
v___jp_1851_:
{
size_t v___x_1853_; size_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1853_ = lean_ptr_addr(v_prop_1791_);
lean_dec_ref(v_prop_1791_);
v___x_1854_ = lean_ptr_addr(v___y_1844_);
v___x_1855_ = lean_usize_dec_eq(v___x_1853_, v___x_1854_);
if (v___x_1855_ == 0)
{
lean_dec_ref(v_h_1792_);
v___y_1849_ = v___y_1852_;
goto v___jp_1848_;
}
else
{
size_t v___x_1856_; size_t v___x_1857_; uint8_t v___x_1858_; 
v___x_1856_ = lean_ptr_addr(v_h_1792_);
lean_dec_ref(v_h_1792_);
v___x_1857_ = lean_ptr_addr(v___y_1852_);
v___x_1858_ = lean_usize_dec_eq(v___x_1856_, v___x_1857_);
if (v___x_1858_ == 0)
{
v___y_1849_ = v___y_1852_;
goto v___jp_1848_;
}
else
{
lean_dec_ref(v___y_1852_);
lean_dec(v___y_1844_);
lean_dec_ref(v_g_1790_);
lean_inc_ref(v_e_1793_);
v_a_1803_ = v_e_1793_;
goto v___jp_1802_;
}
}
}
}
else
{
uint8_t v_tag_1860_; 
lean_dec(v___y_1844_);
lean_dec_ref(v_e_1793_);
lean_dec_ref(v_h_1792_);
lean_dec_ref(v_prop_1791_);
lean_dec_ref(v_g_1790_);
v_tag_1860_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1860_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1793_);
lean_dec_ref(v_h_1792_);
lean_dec_ref(v_prop_1791_);
lean_dec_ref(v_g_1790_);
struct lean_results_1 _res = {v___y_1844_, v___y_1845_};
return _res;
}
}
}
else
{
lean_object* v___x_1861_; lean_object* v_canon_1862_; lean_object* v_cacheInType_1863_; lean_object* v___x_1864_; 
lean_dec_ref(v_g_1790_);
v___x_1861_ = lean_st_ref_get(v_a_1796_);
v_canon_1862_ = lean_ctor_get(v___x_1861_, 11);
lean_inc_ref(v_canon_1862_);
lean_dec(v___x_1861_);
v_cacheInType_1863_ = lean_ctor_get(v_canon_1862_, 1);
lean_inc_ref(v_cacheInType_1863_);
lean_dec_ref(v_canon_1862_);
v___x_1864_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_1863_, v_e_1793_);
lean_dec_ref(v_cacheInType_1863_);
if (lean_obj_tag(v___x_1864_) == 1)
{
lean_object* v_val_1865_; uint8_t v_tag_1866_; 
lean_dec_ref(v_e_1793_);
lean_dec_ref(v_h_1792_);
lean_dec_ref(v_prop_1791_);
v_val_1865_ = lean_ctor_get(v___x_1864_, 0);
lean_inc(v_val_1865_);
lean_dec_ref_known(v___x_1864_, 1);
v_tag_1866_ = 0;
struct lean_results_1 _res = {v_val_1865_, v_tag_1866_};
return _res;
}
else
{
lean_object* v___y_1867_; uint8_t v___y_1868_; 
lean_dec(v___x_1864_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_1791_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
v___y_1867_ = _res.v0;
v___y_1868_ = _res.v1;
}
if (v___y_1868_ == 0)
{
uint8_t v___x_1869_; lean_object* v___y_1870_; uint8_t v___y_1871_; 
v___x_1869_ = 0;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_h_1792_, v___y_1867_, v___x_1869_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_);
v___y_1870_ = _res.v0;
v___y_1871_ = _res.v1;
}
if (v___y_1871_ == 0)
{
lean_object* v___x_1872_; lean_object* v_canon_1873_; lean_object* v_share_1874_; lean_object* v_maxFVar_1875_; lean_object* v_proofInstInfo_1876_; lean_object* v_proofInstInfoFVar_1877_; lean_object* v_letValue_1878_; lean_object* v_inferType_1879_; lean_object* v_getLevel_1880_; lean_object* v_congrInfo_1881_; lean_object* v_defEqI_1882_; lean_object* v_extensions_1883_; lean_object* v_issues_1884_; lean_object* v_instanceOverrides_1885_; uint8_t v_debug_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1905_; 
v___x_1872_ = lean_st_ref_take(v_a_1796_);
v_canon_1873_ = lean_ctor_get(v___x_1872_, 11);
v_share_1874_ = lean_ctor_get(v___x_1872_, 0);
v_maxFVar_1875_ = lean_ctor_get(v___x_1872_, 1);
v_proofInstInfo_1876_ = lean_ctor_get(v___x_1872_, 2);
v_proofInstInfoFVar_1877_ = lean_ctor_get(v___x_1872_, 3);
v_letValue_1878_ = lean_ctor_get(v___x_1872_, 4);
v_inferType_1879_ = lean_ctor_get(v___x_1872_, 5);
v_getLevel_1880_ = lean_ctor_get(v___x_1872_, 6);
v_congrInfo_1881_ = lean_ctor_get(v___x_1872_, 7);
v_defEqI_1882_ = lean_ctor_get(v___x_1872_, 8);
v_extensions_1883_ = lean_ctor_get(v___x_1872_, 9);
v_issues_1884_ = lean_ctor_get(v___x_1872_, 10);
v_instanceOverrides_1885_ = lean_ctor_get(v___x_1872_, 12);
v_debug_1886_ = lean_ctor_get_uint8(v___x_1872_, sizeof(void*)*13);
v_isSharedCheck_1905_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1905_ == 0)
{
v___x_1888_ = v___x_1872_;
v_isShared_1889_ = v_isSharedCheck_1905_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_instanceOverrides_1885_);
lean_inc(v_canon_1873_);
lean_inc(v_issues_1884_);
lean_inc(v_extensions_1883_);
lean_inc(v_defEqI_1882_);
lean_inc(v_congrInfo_1881_);
lean_inc(v_getLevel_1880_);
lean_inc(v_inferType_1879_);
lean_inc(v_letValue_1878_);
lean_inc(v_proofInstInfoFVar_1877_);
lean_inc(v_proofInstInfo_1876_);
lean_inc(v_maxFVar_1875_);
lean_inc(v_share_1874_);
lean_dec(v___x_1872_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1905_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v_cache_1890_; lean_object* v_cacheInType_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1904_; 
v_cache_1890_ = lean_ctor_get(v_canon_1873_, 0);
v_cacheInType_1891_ = lean_ctor_get(v_canon_1873_, 1);
v_isSharedCheck_1904_ = !lean_is_exclusive(v_canon_1873_);
if (v_isSharedCheck_1904_ == 0)
{
v___x_1893_ = v_canon_1873_;
v_isShared_1894_ = v_isSharedCheck_1904_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_cacheInType_1891_);
lean_inc(v_cache_1890_);
lean_dec(v_canon_1873_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1904_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1895_; lean_object* v___x_1897_; 
lean_inc(v___y_1870_);
v___x_1895_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_1891_, v_e_1793_, v___y_1870_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 1, v___x_1895_);
v___x_1897_ = v___x_1893_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v_cache_1890_);
lean_ctor_set(v_reuseFailAlloc_1903_, 1, v___x_1895_);
v___x_1897_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
lean_object* v___x_1899_; 
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 11, v___x_1897_);
v___x_1899_ = v___x_1888_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v_share_1874_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_maxFVar_1875_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v_proofInstInfo_1876_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v_proofInstInfoFVar_1877_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v_letValue_1878_);
lean_ctor_set(v_reuseFailAlloc_1902_, 5, v_inferType_1879_);
lean_ctor_set(v_reuseFailAlloc_1902_, 6, v_getLevel_1880_);
lean_ctor_set(v_reuseFailAlloc_1902_, 7, v_congrInfo_1881_);
lean_ctor_set(v_reuseFailAlloc_1902_, 8, v_defEqI_1882_);
lean_ctor_set(v_reuseFailAlloc_1902_, 9, v_extensions_1883_);
lean_ctor_set(v_reuseFailAlloc_1902_, 10, v_issues_1884_);
lean_ctor_set(v_reuseFailAlloc_1902_, 11, v___x_1897_);
lean_ctor_set(v_reuseFailAlloc_1902_, 12, v_instanceOverrides_1885_);
lean_ctor_set_uint8(v_reuseFailAlloc_1902_, sizeof(void*)*13, v_debug_1886_);
v___x_1899_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
lean_object* v___x_1900_; uint8_t v_tag_1901_; 
v___x_1900_ = lean_st_ref_put(v_a_1796_, v___x_1899_);
v_tag_1901_ = 0;
struct lean_results_1 _res = {v___y_1870_, v_tag_1901_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_e_1793_);
struct lean_results_1 _res = {v___y_1870_, v___y_1871_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1793_);
lean_dec_ref(v_h_1792_);
struct lean_results_1 _res = {v___y_1867_, v___y_1868_};
return _res;
}
}
}
v___jp_1802_:
{
lean_object* v___x_1804_; lean_object* v_canon_1805_; lean_object* v_share_1806_; lean_object* v_maxFVar_1807_; lean_object* v_proofInstInfo_1808_; lean_object* v_proofInstInfoFVar_1809_; lean_object* v_letValue_1810_; lean_object* v_inferType_1811_; lean_object* v_getLevel_1812_; lean_object* v_congrInfo_1813_; lean_object* v_defEqI_1814_; lean_object* v_extensions_1815_; lean_object* v_issues_1816_; lean_object* v_instanceOverrides_1817_; uint8_t v_debug_1818_; lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1837_; 
v___x_1804_ = lean_st_ref_take(v_a_1796_);
v_canon_1805_ = lean_ctor_get(v___x_1804_, 11);
v_share_1806_ = lean_ctor_get(v___x_1804_, 0);
v_maxFVar_1807_ = lean_ctor_get(v___x_1804_, 1);
v_proofInstInfo_1808_ = lean_ctor_get(v___x_1804_, 2);
v_proofInstInfoFVar_1809_ = lean_ctor_get(v___x_1804_, 3);
v_letValue_1810_ = lean_ctor_get(v___x_1804_, 4);
v_inferType_1811_ = lean_ctor_get(v___x_1804_, 5);
v_getLevel_1812_ = lean_ctor_get(v___x_1804_, 6);
v_congrInfo_1813_ = lean_ctor_get(v___x_1804_, 7);
v_defEqI_1814_ = lean_ctor_get(v___x_1804_, 8);
v_extensions_1815_ = lean_ctor_get(v___x_1804_, 9);
v_issues_1816_ = lean_ctor_get(v___x_1804_, 10);
v_instanceOverrides_1817_ = lean_ctor_get(v___x_1804_, 12);
v_debug_1818_ = lean_ctor_get_uint8(v___x_1804_, sizeof(void*)*13);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___x_1804_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1820_ = v___x_1804_;
v_isShared_1821_ = v_isSharedCheck_1837_;
goto v_resetjp_1819_;
}
else
{
lean_inc(v_instanceOverrides_1817_);
lean_inc(v_canon_1805_);
lean_inc(v_issues_1816_);
lean_inc(v_extensions_1815_);
lean_inc(v_defEqI_1814_);
lean_inc(v_congrInfo_1813_);
lean_inc(v_getLevel_1812_);
lean_inc(v_inferType_1811_);
lean_inc(v_letValue_1810_);
lean_inc(v_proofInstInfoFVar_1809_);
lean_inc(v_proofInstInfo_1808_);
lean_inc(v_maxFVar_1807_);
lean_inc(v_share_1806_);
lean_dec(v___x_1804_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1837_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v_cache_1822_; lean_object* v_cacheInType_1823_; lean_object* v___x_1825_; uint8_t v_isShared_1826_; uint8_t v_isSharedCheck_1836_; 
v_cache_1822_ = lean_ctor_get(v_canon_1805_, 0);
v_cacheInType_1823_ = lean_ctor_get(v_canon_1805_, 1);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_canon_1805_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1825_ = v_canon_1805_;
v_isShared_1826_ = v_isSharedCheck_1836_;
goto v_resetjp_1824_;
}
else
{
lean_inc(v_cacheInType_1823_);
lean_inc(v_cache_1822_);
lean_dec(v_canon_1805_);
v___x_1825_ = lean_box(0);
v_isShared_1826_ = v_isSharedCheck_1836_;
goto v_resetjp_1824_;
}
v_resetjp_1824_:
{
lean_object* v___x_1827_; lean_object* v___x_1829_; 
lean_inc_ref(v_a_1803_);
v___x_1827_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_1822_, v_e_1793_, v_a_1803_);
if (v_isShared_1826_ == 0)
{
lean_ctor_set(v___x_1825_, 0, v___x_1827_);
v___x_1829_ = v___x_1825_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v___x_1827_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v_cacheInType_1823_);
v___x_1829_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1831_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 11, v___x_1829_);
v___x_1831_ = v___x_1820_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v_share_1806_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v_maxFVar_1807_);
lean_ctor_set(v_reuseFailAlloc_1834_, 2, v_proofInstInfo_1808_);
lean_ctor_set(v_reuseFailAlloc_1834_, 3, v_proofInstInfoFVar_1809_);
lean_ctor_set(v_reuseFailAlloc_1834_, 4, v_letValue_1810_);
lean_ctor_set(v_reuseFailAlloc_1834_, 5, v_inferType_1811_);
lean_ctor_set(v_reuseFailAlloc_1834_, 6, v_getLevel_1812_);
lean_ctor_set(v_reuseFailAlloc_1834_, 7, v_congrInfo_1813_);
lean_ctor_set(v_reuseFailAlloc_1834_, 8, v_defEqI_1814_);
lean_ctor_set(v_reuseFailAlloc_1834_, 9, v_extensions_1815_);
lean_ctor_set(v_reuseFailAlloc_1834_, 10, v_issues_1816_);
lean_ctor_set(v_reuseFailAlloc_1834_, 11, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1834_, 12, v_instanceOverrides_1817_);
lean_ctor_set_uint8(v_reuseFailAlloc_1834_, sizeof(void*)*13, v_debug_1818_);
v___x_1831_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1832_; uint8_t v_tag_1833_; 
v___x_1832_ = lean_st_ref_put(v_a_1796_, v___x_1831_);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v_a_1803_, v_tag_1833_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(lean_object* v___x_1906_, lean_object* v_snd_1907_, lean_object* v_a_1908_, uint8_t v___x_1909_, lean_object* v_fst_1910_, lean_object* v_f_1911_, lean_object* v___x_1912_, lean_object* v___x_1913_, lean_object* v___x_1914_, lean_object* v_____r_1915_, uint8_t v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_){
_start:
{
lean_object* v_arg_x27_1925_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; uint8_t v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; uint8_t v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1987_; uint8_t v___y_1988_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v___x_1914_, v_a_1908_, v___x_1906_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v___y_1987_ = _res.v0;
v___y_1988_ = _res.v1;
}
if (v___y_1988_ == 0)
{
uint8_t v___x_1989_; 
v___x_1989_ = lean_unbox(v___y_1987_);
lean_dec(v___y_1987_);
switch(v___x_1989_)
{
case 0:
{
lean_object* v___y_1990_; uint8_t v___y_1991_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v___x_1906_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v___y_1990_ = _res.v0;
v___y_1991_ = _res.v1;
}
if (v___y_1991_ == 0)
{
v_arg_x27_1925_ = v___y_1990_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_1992_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_1992_ = 1;
struct lean_results_1 _res = {v___y_1990_, v_tag_1992_};
return _res;
}
}
case 1:
{
lean_object* v___y_1993_; uint8_t v___y_1994_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___x_1906_, v___y_1920_);
v___y_1993_ = _res.v0;
v___y_1994_ = _res.v1;
}
if (v___y_1994_ == 0)
{
lean_object* v___x_1995_; uint8_t v___x_1996_; 
v___x_1995_ = l_Lean_Expr_cleanupAnnotations(v___y_1993_);
lean_dec(v___y_1993_);
v___x_1996_ = l_Lean_Expr_isApp(v___x_1995_);
if (v___x_1996_ == 0)
{
lean_dec_ref(v___x_1995_);
goto v___jp_1978_;
}
else
{
lean_object* v___x_1997_; uint8_t v___x_1998_; 
v___x_1997_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1995_);
v___x_1998_ = l_Lean_Expr_isApp(v___x_1997_);
if (v___x_1998_ == 0)
{
lean_dec_ref(v___x_1997_);
lean_dec_ref(v___x_1995_);
goto v___jp_1978_;
}
else
{
lean_object* v_arg_1999_; lean_object* v_arg_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; uint8_t v___x_2003_; 
v_arg_1999_ = lean_ctor_get(v___x_1995_, 1);
lean_inc_ref(v_arg_1999_);
lean_dec_ref(v___x_1995_);
v_arg_2000_ = lean_ctor_get(v___x_1997_, 1);
lean_inc_ref(v_arg_2000_);
v___x_2001_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1997_);
lean_dec_ref(v___x_1997_);
v___x_2002_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1));
v___x_2003_ = l_Lean_Expr_isConstOf(v___x_2001_, v___x_2002_);
if (v___x_2003_ == 0)
{
lean_object* v___x_2004_; uint8_t v___x_2005_; 
v___x_2004_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2005_ = l_Lean_Expr_isConstOf(v___x_2001_, v___x_2004_);
if (v___x_2005_ == 0)
{
lean_dec_ref(v___x_2001_);
lean_dec_ref(v_arg_2000_);
lean_dec_ref(v_arg_1999_);
goto v___jp_1978_;
}
else
{
lean_object* v___y_2006_; uint8_t v___y_2007_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v___x_2001_, v_arg_2000_, v_arg_1999_, v___x_1906_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
v_arg_x27_1925_ = v___y_2006_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_2008_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_2008_ = 1;
struct lean_results_1 _res = {v___y_2006_, v_tag_2008_};
return _res;
}
}
}
else
{
lean_object* v___y_2009_; uint8_t v___y_2010_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(v___x_2001_, v_arg_2000_, v_arg_1999_, v___x_1906_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v___y_2009_ = _res.v0;
v___y_2010_ = _res.v1;
}
if (v___y_2010_ == 0)
{
v_arg_x27_1925_ = v___y_2009_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_2011_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_2011_ = 1;
struct lean_results_1 _res = {v___y_2009_, v_tag_2011_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2012_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_2012_ = 1;
struct lean_results_1 _res = {v___y_1993_, v_tag_2012_};
return _res;
}
}
default: 
{
goto v___jp_1937_;
}
}
}
else
{
uint8_t v_tag_2013_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_2013_ = 1;
struct lean_results_1 _res = {v___y_1987_, v_tag_2013_};
return _res;
}
v___jp_1924_:
{
size_t v___x_1926_; size_t v___x_1927_; uint8_t v___x_1928_; 
v___x_1926_ = lean_ptr_addr(v___x_1906_);
lean_dec_ref(v___x_1906_);
v___x_1927_ = lean_ptr_addr(v_arg_x27_1925_);
v___x_1928_ = lean_usize_dec_eq(v___x_1926_, v___x_1927_);
if (v___x_1928_ == 0)
{
lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; uint8_t v_tag_1933_; 
lean_dec(v_fst_1910_);
v___x_1929_ = lean_array_fset(v_snd_1907_, v_a_1908_, v_arg_x27_1925_);
v___x_1930_ = lean_box(v___x_1909_);
v___x_1931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
lean_ctor_set(v___x_1931_, 1, v___x_1929_);
v___x_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
v_tag_1933_ = 0;
struct lean_results_1 _res = {v___x_1932_, v_tag_1933_};
return _res;
}
else
{
lean_object* v___x_1934_; lean_object* v___x_1935_; uint8_t v_tag_1936_; 
lean_dec_ref(v_arg_x27_1925_);
v___x_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1934_, 0, v_fst_1910_);
lean_ctor_set(v___x_1934_, 1, v_snd_1907_);
v___x_1935_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1935_, 0, v___x_1934_);
v_tag_1936_ = 0;
struct lean_results_1 _res = {v___x_1935_, v_tag_1936_};
return _res;
}
}
v___jp_1937_:
{
lean_object* v___y_1938_; uint8_t v___y_1939_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_1906_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_);
v___y_1938_ = _res.v0;
v___y_1939_ = _res.v1;
}
if (v___y_1939_ == 0)
{
v_arg_x27_1925_ = v___y_1938_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_1940_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_1940_ = 1;
struct lean_results_1 _res = {v___y_1938_, v_tag_1940_};
return _res;
}
}
v___jp_1941_:
{
lean_object* v___y_1951_; uint8_t v___y_1952_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(v_f_1911_, v___y_1942_, v___y_1950_, v___x_1906_, v___y_1946_, v___y_1943_, v___y_1949_, v___y_1944_, v___y_1947_, v___y_1948_, v___y_1945_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
v_arg_x27_1925_ = v___y_1951_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_1953_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_1953_ = 1;
struct lean_results_1 _res = {v___y_1951_, v_tag_1953_};
return _res;
}
}
v___jp_1954_:
{
lean_object* v___x_1963_; uint8_t v___x_1964_; 
v___x_1963_ = lean_unsigned_to_nat(1u);
v___x_1964_ = lean_nat_dec_lt(v___x_1963_, v___x_1912_);
if (v___x_1964_ == 0)
{
lean_object* v___x_1965_; 
v___x_1965_ = l_outOfBounds___redArg(v___x_1913_);
v___y_1942_ = v___y_1962_;
v___y_1943_ = v___y_1955_;
v___y_1944_ = v___y_1956_;
v___y_1945_ = v___y_1957_;
v___y_1946_ = v___y_1958_;
v___y_1947_ = v___y_1959_;
v___y_1948_ = v___y_1960_;
v___y_1949_ = v___y_1961_;
v___y_1950_ = v___x_1965_;
goto v___jp_1941_;
}
else
{
lean_object* v___x_1966_; 
v___x_1966_ = lean_array_fget_borrowed(v_snd_1907_, v___x_1963_);
lean_inc(v___x_1966_);
v___y_1942_ = v___y_1962_;
v___y_1943_ = v___y_1955_;
v___y_1944_ = v___y_1956_;
v___y_1945_ = v___y_1957_;
v___y_1946_ = v___y_1958_;
v___y_1947_ = v___y_1959_;
v___y_1948_ = v___y_1960_;
v___y_1949_ = v___y_1961_;
v___y_1950_ = v___x_1966_;
goto v___jp_1941_;
}
}
v___jp_1967_:
{
lean_object* v___y_1975_; uint8_t v___y_1976_; 
lean_inc_ref(v___x_1906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v___x_1906_, v___x_1909_, v___y_1971_, v___y_1968_, v___y_1974_, v___y_1969_, v___y_1972_, v___y_1973_, v___y_1970_);
v___y_1975_ = _res.v0;
v___y_1976_ = _res.v1;
}
if (v___y_1976_ == 0)
{
v_arg_x27_1925_ = v___y_1975_;
goto v___jp_1924_;
}
else
{
uint8_t v_tag_1977_; 
lean_dec(v_fst_1910_);
lean_dec(v_snd_1907_);
lean_dec_ref(v___x_1906_);
v_tag_1977_ = 1;
struct lean_results_1 _res = {v___y_1975_, v_tag_1977_};
return _res;
}
}
v___jp_1978_:
{
lean_object* v___x_1979_; uint8_t v___x_1980_; 
v___x_1979_ = lean_unsigned_to_nat(2u);
v___x_1980_ = lean_nat_dec_eq(v_a_1908_, v___x_1979_);
if (v___x_1980_ == 0)
{
v___y_1968_ = v___y_1917_;
v___y_1969_ = v___y_1919_;
v___y_1970_ = v___y_1922_;
v___y_1971_ = v___y_1916_;
v___y_1972_ = v___y_1920_;
v___y_1973_ = v___y_1921_;
v___y_1974_ = v___y_1918_;
goto v___jp_1967_;
}
else
{
lean_object* v___x_1981_; uint8_t v___x_1982_; 
v___x_1981_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_1982_ = l_Lean_Expr_isConstOf(v_f_1911_, v___x_1981_);
if (v___x_1982_ == 0)
{
v___y_1968_ = v___y_1917_;
v___y_1969_ = v___y_1919_;
v___y_1970_ = v___y_1922_;
v___y_1971_ = v___y_1916_;
v___y_1972_ = v___y_1920_;
v___y_1973_ = v___y_1921_;
v___y_1974_ = v___y_1918_;
goto v___jp_1967_;
}
else
{
lean_object* v___x_1983_; uint8_t v___x_1984_; 
v___x_1983_ = lean_unsigned_to_nat(0u);
v___x_1984_ = lean_nat_dec_lt(v___x_1983_, v___x_1912_);
if (v___x_1984_ == 0)
{
lean_object* v___x_1985_; 
v___x_1985_ = l_outOfBounds___redArg(v___x_1913_);
v___y_1955_ = v___y_1917_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1922_;
v___y_1958_ = v___y_1916_;
v___y_1959_ = v___y_1920_;
v___y_1960_ = v___y_1921_;
v___y_1961_ = v___y_1918_;
v___y_1962_ = v___x_1985_;
goto v___jp_1954_;
}
else
{
lean_object* v___x_1986_; 
v___x_1986_ = lean_array_fget_borrowed(v_snd_1907_, v___x_1983_);
lean_inc(v___x_1986_);
v___y_1955_ = v___y_1917_;
v___y_1956_ = v___y_1919_;
v___y_1957_ = v___y_1922_;
v___y_1958_ = v___y_1916_;
v___y_1959_ = v___y_1920_;
v___y_1960_ = v___y_1921_;
v___y_1961_ = v___y_1918_;
v___y_1962_ = v___x_1986_;
goto v___jp_1954_;
}
}
}
}
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2017_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_2018_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__1));
v___x_2019_ = l_Lean_Name_append(v___x_2018_, v___x_2017_);
return v___x_2019_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__3));
v___x_2022_ = l_Lean_stringToMessageData(v___x_2021_);
return v___x_2022_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2024_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__5));
v___x_2025_ = l_Lean_stringToMessageData(v___x_2024_);
return v___x_2025_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__7));
v___x_2028_ = l_Lean_stringToMessageData(v___x_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(lean_object* v_upperBound_2029_, lean_object* v___x_2030_, lean_object* v_f_2031_, lean_object* v___x_2032_, lean_object* v_a_2033_, lean_object* v_b_2034_, uint8_t v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_){
_start:
{
lean_object* v___y_2044_; uint8_t v___x_2055_; 
v___x_2055_ = lean_nat_dec_lt(v_a_2033_, v_upperBound_2029_);
if (v___x_2055_ == 0)
{
uint8_t v_tag_2056_; 
lean_dec(v_a_2033_);
v_tag_2056_ = 0;
struct lean_results_1 _res = {v_b_2034_, v_tag_2056_};
return _res;
}
else
{
lean_object* v_toCold_2057_; lean_object* v_options_2058_; lean_object* v_fst_2059_; lean_object* v_snd_2060_; lean_object* v___x_2062_; uint8_t v_isShared_2063_; uint8_t v_isSharedCheck_2111_; 
v_toCold_2057_ = lean_ctor_get(v___y_2040_, 0);
v_options_2058_ = lean_ctor_get(v_toCold_2057_, 2);
v_fst_2059_ = lean_ctor_get(v_b_2034_, 0);
v_snd_2060_ = lean_ctor_get(v_b_2034_, 1);
v_isSharedCheck_2111_ = !lean_is_exclusive(v_b_2034_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2062_ = v_b_2034_;
v_isShared_2063_ = v_isSharedCheck_2111_;
goto v_resetjp_2061_;
}
else
{
lean_inc(v_snd_2060_);
lean_inc(v_fst_2059_);
lean_dec(v_b_2034_);
v___x_2062_ = lean_box(0);
v_isShared_2063_ = v_isSharedCheck_2111_;
goto v_resetjp_2061_;
}
v_resetjp_2061_:
{
lean_object* v_inheritedTraceOptions_2064_; uint8_t v_hasTrace_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v_inheritedTraceOptions_2064_ = lean_ctor_get(v_toCold_2057_, 11);
v_hasTrace_2065_ = lean_ctor_get_uint8(v_options_2058_, sizeof(void*)*1);
v___x_2066_ = l_Lean_instInhabitedExpr;
v___x_2067_ = lean_array_fget(v_snd_2060_, v_a_2033_);
if (v_hasTrace_2065_ == 0)
{
lean_del_object(v___x_2062_);
goto v___jp_2068_;
}
else
{
lean_object* v___x_2071_; lean_object* v___x_2072_; uint8_t v___x_2073_; 
v___x_2071_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_2072_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2);
v___x_2073_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2064_, v_options_2058_, v___x_2072_);
if (v___x_2073_ == 0)
{
lean_del_object(v___x_2062_);
goto v___jp_2068_;
}
else
{
lean_object* v___y_2074_; uint8_t v___y_2075_; 
lean_inc(v___x_2067_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v___x_2032_, v_a_2033_, v___x_2067_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
lean_object* v___x_2076_; 
lean_inc(v___x_2067_);
v___x_2076_ = lean_infer_type(v___x_2067_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
if (lean_ptr_tag(v___x_2076_) == 0)
{
lean_object* v_a_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2107_; 
v_a_2077_ = lean_ctor_get(v___x_2076_, 0);
v_isSharedCheck_2107_ = !lean_is_exclusive(v___x_2076_);
if (v_isSharedCheck_2107_ == 0)
{
v___x_2079_ = v___x_2076_;
v_isShared_2080_ = v_isSharedCheck_2107_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_a_2077_);
lean_dec(v___x_2076_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2107_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2081_; lean_object* v___y_2083_; uint8_t v___x_2102_; 
v___x_2081_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4);
v___x_2102_ = lean_unbox(v___y_2074_);
lean_dec(v___y_2074_);
switch(v___x_2102_)
{
case 0:
{
lean_object* v___x_2103_; 
v___x_2103_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1));
v___y_2083_ = v___x_2103_;
goto v___jp_2082_;
}
case 1:
{
lean_object* v___x_2104_; 
v___x_2104_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3));
v___y_2083_ = v___x_2104_;
goto v___jp_2082_;
}
case 2:
{
lean_object* v___x_2105_; 
v___x_2105_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5));
v___y_2083_ = v___x_2105_;
goto v___jp_2082_;
}
case 3:
{
lean_object* v___x_2106_; 
v___x_2106_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7));
v___y_2083_ = v___x_2106_;
goto v___jp_2082_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2082_:
{
lean_object* v___x_2085_; 
lean_inc(v___y_2083_);
if (v_isShared_2080_ == 0)
{
lean_ctor_set(v___x_2079_, 0, v___y_2083_);
v___x_2085_ = v___x_2079_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2101_; 
v_reuseFailAlloc_2101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2101_, 0, v___y_2083_);
v___x_2085_ = v_reuseFailAlloc_2101_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
lean_object* v___x_2087_; 
if (v_isShared_2063_ == 0)
{
lean_ctor_set_tag(v___x_2062_, 8);
lean_ctor_set(v___x_2062_, 1, v___x_2085_);
lean_ctor_set(v___x_2062_, 0, v___x_2081_);
v___x_2087_ = v___x_2062_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v___x_2081_);
lean_ctor_set(v_reuseFailAlloc_2100_, 1, v___x_2085_);
v___x_2087_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___y_2096_; uint8_t v___y_2097_; 
v___x_2088_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6);
v___x_2089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2089_, 0, v___x_2087_);
lean_ctor_set(v___x_2089_, 1, v___x_2088_);
lean_inc(v___x_2067_);
v___x_2090_ = l_Lean_MessageData_ofExpr(v___x_2067_);
v___x_2091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2091_, 0, v___x_2089_);
lean_ctor_set(v___x_2091_, 1, v___x_2090_);
v___x_2092_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8);
v___x_2093_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2093_, 0, v___x_2091_);
lean_ctor_set(v___x_2093_, 1, v___x_2092_);
v___x_2094_ = l_Lean_MessageData_ofExpr(v_a_2077_);
v___x_2095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2093_);
lean_ctor_set(v___x_2095_, 1, v___x_2094_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v___x_2071_, v___x_2095_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
lean_object* v___x_2098_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_2067_, v_snd_2060_, v_a_2033_, v___x_2055_, v_fst_2059_, v_f_2031_, v___x_2030_, v___x_2066_, v___x_2032_, v___y_2096_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v___x_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2098_, 0, _res.v0);
}
v___y_2044_ = v___x_2098_;
goto v___jp_2043_;
}
else
{
uint8_t v_tag_2099_; 
lean_dec(v___x_2067_);
lean_dec(v_snd_2060_);
lean_dec(v_fst_2059_);
lean_dec(v_a_2033_);
v_tag_2099_ = 1;
struct lean_results_1 _res = {v___y_2096_, v_tag_2099_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_2108_; uint8_t v_tag_2109_; 
lean_dec(v___y_2074_);
lean_dec(v___x_2067_);
lean_del_object(v___x_2062_);
lean_dec(v_snd_2060_);
lean_dec(v_fst_2059_);
lean_dec(v_a_2033_);
v_a_2108_ = lean_ctor_get(v___x_2076_, 0);
lean_inc(v_a_2108_);
lean_dec_ref_known(v___x_2076_, 1);
v_tag_2109_ = 1;
struct lean_results_1 _res = {v_a_2108_, v_tag_2109_};
return _res;
}
}
else
{
uint8_t v_tag_2110_; 
lean_dec(v___x_2067_);
lean_del_object(v___x_2062_);
lean_dec(v_snd_2060_);
lean_dec(v_fst_2059_);
lean_dec(v_a_2033_);
v_tag_2110_ = 1;
struct lean_results_1 _res = {v___y_2074_, v_tag_2110_};
return _res;
}
}
}
v___jp_2068_:
{
lean_object* v___x_2069_; lean_object* v___x_2070_; 
v___x_2069_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_2067_, v_snd_2060_, v_a_2033_, v___x_2055_, v_fst_2059_, v_f_2031_, v___x_2030_, v___x_2066_, v___x_2032_, v___x_2069_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_);
v___x_2070_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2070_, 0, _res.v0);
}
v___y_2044_ = v___x_2070_;
goto v___jp_2043_;
}
}
}
v___jp_2043_:
{
if (lean_ptr_tag(v___y_2044_) == 0)
{
lean_object* v_a_2045_; 
v_a_2045_ = lean_ctor_get(v___y_2044_, 0);
lean_inc(v_a_2045_);
lean_dec_ref_known(v___y_2044_, 1);
if (lean_obj_tag(v_a_2045_) == 0)
{
lean_object* v_a_2046_; uint8_t v_tag_2047_; 
lean_dec(v_a_2033_);
v_a_2046_ = lean_ctor_get(v_a_2045_, 0);
lean_inc(v_a_2046_);
lean_dec_ref_known(v_a_2045_, 1);
v_tag_2047_ = 0;
struct lean_results_1 _res = {v_a_2046_, v_tag_2047_};
return _res;
}
else
{
lean_object* v_a_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
v_a_2048_ = lean_ctor_get(v_a_2045_, 0);
lean_inc(v_a_2048_);
lean_dec_ref_known(v_a_2045_, 1);
v___x_2049_ = lean_unsigned_to_nat(1u);
v___x_2050_ = lean_nat_add(v_a_2033_, v___x_2049_);
lean_dec(v_a_2033_);
v_a_2033_ = v___x_2050_;
v_b_2034_ = v_a_2048_;
goto _start;
}
}
else
{
lean_object* v_a_2053_; uint8_t v_tag_2054_; 
lean_dec(v_a_2033_);
v_a_2053_ = lean_ctor_get(v___y_2044_, 0);
lean_inc(v_a_2053_);
lean_dec_ref_known(v___y_2044_, 1);
v_tag_2054_ = 1;
struct lean_results_1 _res = {v_a_2053_, v_tag_2054_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(lean_object* v_e_2112_, uint8_t v_a_2113_, lean_object* v_a_2114_, lean_object* v_a_2115_, lean_object* v_a_2116_, lean_object* v_a_2117_, lean_object* v_a_2118_, lean_object* v_a_2119_){
_start:
{
lean_object* v___y_2122_; uint8_t v_modified_2123_; lean_object* v_f_2124_; uint8_t v___y_2125_; lean_object* v___y_2126_; lean_object* v___y_2127_; lean_object* v___y_2128_; lean_object* v___y_2129_; lean_object* v___y_2130_; lean_object* v___y_2131_; lean_object* v___y_2158_; lean_object* v_args_2159_; uint8_t v_modified_2160_; uint8_t v___y_2161_; lean_object* v___y_2162_; lean_object* v___y_2163_; lean_object* v___y_2164_; lean_object* v___y_2165_; lean_object* v___y_2166_; lean_object* v___y_2167_; lean_object* v___y_2175_; lean_object* v___y_2176_; uint8_t v___y_2177_; lean_object* v___y_2178_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___y_2182_; lean_object* v___y_2183_; lean_object* v___x_2191_; lean_object* v_f_2193_; lean_object* v_args_2194_; uint8_t v___y_2195_; lean_object* v___y_2196_; lean_object* v___y_2197_; lean_object* v___y_2198_; lean_object* v___y_2199_; lean_object* v___y_2200_; lean_object* v___y_2201_; lean_object* v___x_2227_; uint8_t v___x_2228_; 
v___x_2191_ = l_Lean_instInhabitedExpr;
v___x_2227_ = l_Lean_Expr_getAppFn(v_e_2112_);
v___x_2228_ = l_Lean_Expr_isApp(v_e_2112_);
if (v___x_2228_ == 0)
{
lean_object* v___x_2229_; 
v___x_2229_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
v_f_2193_ = v___x_2227_;
v_args_2194_ = v___x_2229_;
v___y_2195_ = v_a_2113_;
v___y_2196_ = v_a_2114_;
v___y_2197_ = v_a_2115_;
v___y_2198_ = v_a_2116_;
v___y_2199_ = v_a_2117_;
v___y_2200_ = v_a_2118_;
v___y_2201_ = v_a_2119_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2230_; lean_object* v___x_2231_; 
v___x_2230_ = l_Lean_Expr_getAppNumArgs(v_e_2112_);
v___x_2231_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2230_, v_e_2112_);
lean_dec(v___x_2230_);
v_f_2193_ = v___x_2227_;
v_args_2194_ = v___x_2231_;
v___y_2195_ = v_a_2113_;
v___y_2196_ = v_a_2114_;
v___y_2197_ = v_a_2115_;
v___y_2198_ = v_a_2116_;
v___y_2199_ = v_a_2117_;
v___y_2200_ = v_a_2118_;
v___y_2201_ = v_a_2119_;
goto v___jp_2192_;
}
v___jp_2121_:
{
lean_object* v___x_2132_; lean_object* v___y_2133_; uint8_t v___y_2134_; 
v___x_2132_ = lean_box(0);
lean_inc_ref(v_f_2124_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfo(v_f_2124_, v___x_2132_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_);
v___y_2133_ = _res.v0;
v___y_2134_ = _res.v1;
}
if (v___y_2134_ == 0)
{
lean_object* v_paramInfo_2135_; lean_object* v___x_2137_; uint8_t v_isShared_2138_; uint8_t v_isSharedCheck_2154_; 
v_paramInfo_2135_ = lean_ctor_get(v___y_2133_, 0);
v_isSharedCheck_2154_ = !lean_is_exclusive(v___y_2133_);
if (v_isSharedCheck_2154_ == 0)
{
lean_object* v_unused_2155_; 
v_unused_2155_ = lean_ctor_get(v___y_2133_, 1);
lean_dec(v_unused_2155_);
v___x_2137_ = v___y_2133_;
v_isShared_2138_ = v_isSharedCheck_2154_;
goto v_resetjp_2136_;
}
else
{
lean_inc(v_paramInfo_2135_);
lean_dec(v___y_2133_);
v___x_2137_ = lean_box(0);
v_isShared_2138_ = v_isSharedCheck_2154_;
goto v_resetjp_2136_;
}
v_resetjp_2136_:
{
lean_object* v___x_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2143_; 
v___x_2139_ = lean_array_get_size(v___y_2122_);
v___x_2140_ = lean_unsigned_to_nat(0u);
v___x_2141_ = lean_box(v_modified_2123_);
if (v_isShared_2138_ == 0)
{
lean_ctor_set(v___x_2137_, 1, v___y_2122_);
lean_ctor_set(v___x_2137_, 0, v___x_2141_);
v___x_2143_ = v___x_2137_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2153_; 
v_reuseFailAlloc_2153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2153_, 0, v___x_2141_);
lean_ctor_set(v_reuseFailAlloc_2153_, 1, v___y_2122_);
v___x_2143_ = v_reuseFailAlloc_2153_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
lean_object* v___y_2144_; uint8_t v___y_2145_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v___x_2139_, v___x_2139_, v_f_2124_, v_paramInfo_2135_, v___x_2140_, v___x_2143_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_);
v___y_2144_ = _res.v0;
v___y_2145_ = _res.v1;
}
lean_dec_ref(v_paramInfo_2135_);
if (v___y_2145_ == 0)
{
lean_object* v_fst_2146_; uint8_t v___x_2147_; 
v_fst_2146_ = lean_ctor_get(v___y_2144_, 0);
v___x_2147_ = lean_unbox(v_fst_2146_);
if (v___x_2147_ == 0)
{
uint8_t v_tag_2148_; 
lean_dec(v___y_2144_);
lean_dec_ref(v_f_2124_);
v_tag_2148_ = 0;
struct lean_results_1 _res = {v_e_2112_, v_tag_2148_};
return _res;
}
else
{
lean_object* v_snd_2149_; lean_object* v___x_2150_; uint8_t v_tag_2151_; 
lean_dec_ref(v_e_2112_);
v_snd_2149_ = lean_ctor_get(v___y_2144_, 1);
lean_inc(v_snd_2149_);
lean_dec(v___y_2144_);
v___x_2150_ = l_Lean_mkAppN(v_f_2124_, v_snd_2149_);
lean_dec(v_snd_2149_);
v_tag_2151_ = 0;
struct lean_results_1 _res = {v___x_2150_, v_tag_2151_};
return _res;
}
}
else
{
uint8_t v_tag_2152_; 
lean_dec_ref(v_f_2124_);
lean_dec_ref(v_e_2112_);
v_tag_2152_ = 1;
struct lean_results_1 _res = {v___y_2144_, v_tag_2152_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2156_; 
lean_dec_ref(v_f_2124_);
lean_dec_ref(v___y_2122_);
lean_dec_ref(v_e_2112_);
v_tag_2156_ = 1;
struct lean_results_1 _res = {v___y_2133_, v_tag_2156_};
return _res;
}
}
v___jp_2157_:
{
lean_object* v___y_2168_; uint8_t v___y_2169_; 
lean_inc_ref(v___y_2158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___y_2158_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
v___y_2168_ = _res.v0;
v___y_2169_ = _res.v1;
}
if (v___y_2169_ == 0)
{
size_t v___x_2170_; size_t v___x_2171_; uint8_t v___x_2172_; 
v___x_2170_ = lean_ptr_addr(v___y_2158_);
v___x_2171_ = lean_ptr_addr(v___y_2168_);
v___x_2172_ = lean_usize_dec_eq(v___x_2170_, v___x_2171_);
if (v___x_2172_ == 0)
{
uint8_t v___x_2173_; 
lean_dec_ref(v___y_2158_);
v___x_2173_ = 1;
v___y_2122_ = v_args_2159_;
v_modified_2123_ = v___x_2173_;
v_f_2124_ = v___y_2168_;
v___y_2125_ = v___y_2161_;
v___y_2126_ = v___y_2162_;
v___y_2127_ = v___y_2163_;
v___y_2128_ = v___y_2164_;
v___y_2129_ = v___y_2165_;
v___y_2130_ = v___y_2166_;
v___y_2131_ = v___y_2167_;
goto v___jp_2121_;
}
else
{
lean_dec(v___y_2168_);
v___y_2122_ = v_args_2159_;
v_modified_2123_ = v_modified_2160_;
v_f_2124_ = v___y_2158_;
v___y_2125_ = v___y_2161_;
v___y_2126_ = v___y_2162_;
v___y_2127_ = v___y_2163_;
v___y_2128_ = v___y_2164_;
v___y_2129_ = v___y_2165_;
v___y_2130_ = v___y_2166_;
v___y_2131_ = v___y_2167_;
goto v___jp_2121_;
}
}
else
{
lean_dec_ref(v_args_2159_);
lean_dec_ref(v___y_2158_);
lean_dec_ref(v_e_2112_);
struct lean_results_1 _res = {v___y_2168_, v___y_2169_};
return _res;
}
}
v___jp_2174_:
{
uint8_t v_modified_2184_; lean_object* v___x_2185_; uint8_t v_modified_2186_; 
v_modified_2184_ = 0;
v___x_2185_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v_modified_2186_ = l_Lean_Expr_isConstOf(v___y_2175_, v___x_2185_);
if (v_modified_2186_ == 0)
{
v___y_2158_ = v___y_2175_;
v_args_2159_ = v___y_2176_;
v_modified_2160_ = v_modified_2184_;
v___y_2161_ = v___y_2177_;
v___y_2162_ = v___y_2178_;
v___y_2163_ = v___y_2179_;
v___y_2164_ = v___y_2180_;
v___y_2165_ = v___y_2181_;
v___y_2166_ = v___y_2182_;
v___y_2167_ = v___y_2183_;
goto v___jp_2157_;
}
else
{
lean_object* v___y_2187_; uint8_t v___y_2188_; 
lean_inc_ref(v___y_2176_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v___y_2176_, v___y_2181_);
v___y_2187_ = _res.v0;
v___y_2188_ = _res.v1;
}
if (v___y_2188_ == 0)
{
if (lean_obj_tag(v___y_2187_) == 1)
{
lean_object* v_val_2189_; 
lean_dec_ref(v___y_2176_);
v_val_2189_ = lean_ctor_get(v___y_2187_, 0);
lean_inc(v_val_2189_);
lean_dec_ref_known(v___y_2187_, 1);
v___y_2158_ = v___y_2175_;
v_args_2159_ = v_val_2189_;
v_modified_2160_ = v_modified_2186_;
v___y_2161_ = v___y_2177_;
v___y_2162_ = v___y_2178_;
v___y_2163_ = v___y_2179_;
v___y_2164_ = v___y_2180_;
v___y_2165_ = v___y_2181_;
v___y_2166_ = v___y_2182_;
v___y_2167_ = v___y_2183_;
goto v___jp_2157_;
}
else
{
lean_dec(v___y_2187_);
v___y_2158_ = v___y_2175_;
v_args_2159_ = v___y_2176_;
v_modified_2160_ = v_modified_2184_;
v___y_2161_ = v___y_2177_;
v___y_2162_ = v___y_2178_;
v___y_2163_ = v___y_2179_;
v___y_2164_ = v___y_2180_;
v___y_2165_ = v___y_2181_;
v___y_2166_ = v___y_2182_;
v___y_2167_ = v___y_2183_;
goto v___jp_2157_;
}
}
else
{
uint8_t v_tag_2190_; 
lean_dec_ref(v___y_2176_);
lean_dec_ref(v___y_2175_);
lean_dec_ref(v_e_2112_);
v_tag_2190_ = 1;
struct lean_results_1 _res = {v___y_2187_, v_tag_2190_};
return _res;
}
}
}
v___jp_2192_:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; uint8_t v___x_2204_; 
v___x_2202_ = lean_array_get_size(v_args_2194_);
v___x_2203_ = lean_unsigned_to_nat(2u);
v___x_2204_ = lean_nat_dec_eq(v___x_2202_, v___x_2203_);
if (v___x_2204_ == 0)
{
v___y_2175_ = v_f_2193_;
v___y_2176_ = v_args_2194_;
v___y_2177_ = v___y_2195_;
v___y_2178_ = v___y_2196_;
v___y_2179_ = v___y_2197_;
v___y_2180_ = v___y_2198_;
v___y_2181_ = v___y_2199_;
v___y_2182_ = v___y_2200_;
v___y_2183_ = v___y_2201_;
goto v___jp_2174_;
}
else
{
lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2205_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___closed__1));
v___x_2206_ = l_Lean_Expr_isConstOf(v_f_2193_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2207_; uint8_t v___x_2208_; 
v___x_2207_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2208_ = l_Lean_Expr_isConstOf(v_f_2193_, v___x_2207_);
if (v___x_2208_ == 0)
{
v___y_2175_ = v_f_2193_;
v___y_2176_ = v_args_2194_;
v___y_2177_ = v___y_2195_;
v___y_2178_ = v___y_2196_;
v___y_2179_ = v___y_2197_;
v___y_2180_ = v___y_2198_;
v___y_2181_ = v___y_2199_;
v___y_2182_ = v___y_2200_;
v___y_2183_ = v___y_2201_;
goto v___jp_2174_;
}
else
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2209_ = lean_unsigned_to_nat(0u);
v___x_2210_ = lean_array_get(v___x_2191_, v_args_2194_, v___x_2209_);
v___x_2211_ = lean_unsigned_to_nat(1u);
v___x_2212_ = lean_array_get(v___x_2191_, v_args_2194_, v___x_2211_);
lean_dec_ref(v_args_2194_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_f_2193_, v___x_2210_, v___x_2212_, v_e_2112_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_);
}
}
else
{
lean_object* v___x_2215_; lean_object* v_prop_2216_; lean_object* v___y_2217_; uint8_t v___y_2218_; 
v___x_2215_ = lean_unsigned_to_nat(0u);
v_prop_2216_ = lean_array_get_borrowed(v___x_2191_, v_args_2194_, v___x_2215_);
lean_inc(v_prop_2216_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_2216_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_);
v___y_2217_ = _res.v0;
v___y_2218_ = _res.v1;
}
if (v___y_2218_ == 0)
{
size_t v___x_2219_; size_t v___x_2220_; uint8_t v___x_2221_; 
v___x_2219_ = lean_ptr_addr(v_prop_2216_);
v___x_2220_ = lean_ptr_addr(v___y_2217_);
v___x_2221_ = lean_usize_dec_eq(v___x_2219_, v___x_2220_);
if (v___x_2221_ == 0)
{
lean_object* v___x_2222_; lean_object* v___x_2223_; lean_object* v___x_2224_; uint8_t v_tag_2225_; 
lean_dec_ref(v_e_2112_);
v___x_2222_ = lean_unsigned_to_nat(1u);
v___x_2223_ = lean_array_get(v___x_2191_, v_args_2194_, v___x_2222_);
lean_dec_ref(v_args_2194_);
v___x_2224_ = l_Lean_mkAppB(v_f_2193_, v___y_2217_, v___x_2223_);
v_tag_2225_ = 0;
struct lean_results_1 _res = {v___x_2224_, v_tag_2225_};
return _res;
}
else
{
uint8_t v_tag_2226_; 
lean_dec(v___y_2217_);
lean_dec_ref(v_args_2194_);
lean_dec_ref(v_f_2193_);
v_tag_2226_ = 0;
struct lean_results_1 _res = {v_e_2112_, v_tag_2226_};
return _res;
}
}
else
{
lean_dec_ref(v_args_2194_);
lean_dec_ref(v_f_2193_);
lean_dec_ref(v_e_2112_);
struct lean_results_1 _res = {v___y_2217_, v___y_2218_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(lean_object* v_e_2232_, uint8_t v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
uint8_t v___x_2249_; 
v___x_2249_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(v_e_2232_);
if (v___x_2249_ == 0)
{
lean_object* v_f_2250_; 
v_f_2250_ = l_Lean_Expr_getAppFn(v_e_2232_);
if (lean_ptr_tag(v_f_2250_) == 4)
{
lean_object* v_declName_2251_; lean_object* v___x_2252_; uint8_t v___x_2253_; 
v_declName_2251_ = lean_ctor_get(v_f_2250_, 0);
lean_inc(v_declName_2251_);
lean_dec_ref_known(v_f_2250_, 2);
v___x_2252_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2));
v___x_2253_ = lean_name_eq(v_declName_2251_, v___x_2252_);
if (v___x_2253_ == 0)
{
lean_object* v___x_2254_; uint8_t v___x_2255_; 
v___x_2254_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6));
v___x_2255_ = lean_name_eq(v_declName_2251_, v___x_2254_);
if (v___x_2255_ == 0)
{
lean_object* v___x_2256_; uint8_t v___x_2257_; 
v___x_2256_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4));
v___x_2257_ = lean_name_eq(v_declName_2251_, v___x_2256_);
if (v___x_2257_ == 0)
{
lean_object* v___x_2258_; uint8_t v___x_2259_; 
v___x_2258_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_2259_ = lean_name_eq(v_declName_2251_, v___x_2258_);
if (v___x_2259_ == 0)
{
lean_object* v___x_2260_; uint8_t v___x_2261_; 
v___x_2260_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_2261_ = lean_name_eq(v_declName_2251_, v___x_2260_);
if (v___x_2261_ == 0)
{
lean_object* v___y_2262_; uint8_t v___y_2263_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_2251_, v_a_2239_);
v___y_2262_ = _res.v0;
v___y_2263_ = _res.v1;
}
if (v___y_2263_ == 0)
{
if (lean_obj_tag(v___y_2262_) == 1)
{
lean_object* v_val_2264_; lean_object* v___y_2265_; uint8_t v___y_2266_; 
v_val_2264_ = lean_ctor_get(v___y_2262_, 0);
lean_inc(v_val_2264_);
lean_dec_ref_known(v___y_2262_, 1);
lean_inc_ref(v_e_2232_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_val_2264_, v_e_2232_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
lean_dec(v_val_2264_);
if (v___y_2266_ == 0)
{
if (!lean_is_scalar(v___y_2265_))
{
lean_object* v_val_2268_; uint8_t v_tag_2269_; 
lean_dec_ref(v_e_2232_);
v_val_2268_ = lean_ctor_get(v___y_2265_, 0);
lean_inc(v_val_2268_);
lean_dec_ref_known(v___y_2265_, 1);
v_tag_2269_ = 0;
struct lean_results_1 _res = {v_val_2268_, v_tag_2269_};
return _res;
}
else
{
uint8_t v_tag_2267_; 
v_tag_2267_ = 0;
struct lean_results_1 _res = {v_e_2232_, v_tag_2267_};
return _res;
}
}
else
{
uint8_t v_tag_2270_; 
lean_dec_ref(v_e_2232_);
v_tag_2270_ = 1;
struct lean_results_1 _res = {v___y_2265_, v_tag_2270_};
return _res;
}
}
else
{
uint8_t v_tag_2271_; 
lean_dec(v___y_2262_);
v_tag_2271_ = 0;
struct lean_results_1 _res = {v_e_2232_, v_tag_2271_};
return _res;
}
}
else
{
uint8_t v_tag_2272_; 
lean_dec_ref(v_e_2232_);
v_tag_2272_ = 1;
struct lean_results_1 _res = {v___y_2262_, v_tag_2272_};
return _res;
}
}
else
{
lean_dec(v_declName_2251_);
goto v___jp_2241_;
}
}
else
{
lean_dec(v_declName_2251_);
goto v___jp_2241_;
}
}
else
{
lean_dec(v_declName_2251_);
goto v___jp_2241_;
}
}
else
{
lean_dec(v_declName_2251_);
goto v___jp_2241_;
}
}
else
{
lean_dec(v_declName_2251_);
goto v___jp_2241_;
}
}
else
{
uint8_t v_tag_2273_; 
lean_dec_ref(v_f_2250_);
v_tag_2273_ = 0;
struct lean_results_1 _res = {v_e_2232_, v_tag_2273_};
return _res;
}
}
else
{
lean_object* v___x_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; 
lean_inc_ref(v_e_2232_);
v___x_2274_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed), 8, 1);
lean_closure_set(v___x_2274_, 0, v_e_2232_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_SymM_run___redArg(v___x_2274_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
if (lean_obj_tag(v___y_2275_) == 1)
{
lean_object* v_val_2277_; lean_object* v___x_2278_; uint8_t v_tag_2279_; 
lean_dec_ref(v_e_2232_);
v_val_2277_ = lean_ctor_get(v___y_2275_, 0);
lean_inc(v_val_2277_);
lean_dec_ref_known(v___y_2275_, 1);
v___x_2278_ = l_Lean_mkNatLit(v_val_2277_);
v_tag_2279_ = 0;
struct lean_results_1 _res = {v___x_2278_, v_tag_2279_};
return _res;
}
else
{
lean_object* v___y_2280_; uint8_t v___y_2281_; 
lean_dec(v___y_2275_);
lean_inc_ref(v_e_2232_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_isOffset_x3f(v_e_2232_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
v___y_2280_ = _res.v0;
v___y_2281_ = _res.v1;
}
if (v___y_2281_ == 0)
{
if (lean_obj_tag(v___y_2280_) == 1)
{
lean_object* v_val_2282_; lean_object* v_fst_2283_; lean_object* v_snd_2284_; lean_object* v___x_2285_; uint8_t v_tag_2286_; 
lean_dec_ref(v_e_2232_);
v_val_2282_ = lean_ctor_get(v___y_2280_, 0);
lean_inc(v_val_2282_);
lean_dec_ref_known(v___y_2280_, 1);
v_fst_2283_ = lean_ctor_get(v_val_2282_, 0);
lean_inc(v_fst_2283_);
v_snd_2284_ = lean_ctor_get(v_val_2282_, 1);
lean_inc(v_snd_2284_);
lean_dec(v_val_2282_);
v___x_2285_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(v_fst_2283_, v_snd_2284_);
v_tag_2286_ = 0;
struct lean_results_1 _res = {v___x_2285_, v_tag_2286_};
return _res;
}
else
{
uint8_t v_tag_2287_; 
lean_dec(v___y_2280_);
v_tag_2287_ = 0;
struct lean_results_1 _res = {v_e_2232_, v_tag_2287_};
return _res;
}
}
else
{
uint8_t v_tag_2288_; 
lean_dec_ref(v_e_2232_);
v_tag_2288_ = 1;
struct lean_results_1 _res = {v___y_2280_, v_tag_2288_};
return _res;
}
}
}
else
{
uint8_t v_tag_2289_; 
lean_dec_ref(v_e_2232_);
v_tag_2289_ = 1;
struct lean_results_1 _res = {v___y_2275_, v_tag_2289_};
return _res;
}
}
v___jp_2241_:
{
lean_object* v___y_2242_; uint8_t v___y_2243_; 
lean_inc_ref(v_e_2232_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_e_2232_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
v___y_2242_ = _res.v0;
v___y_2243_ = _res.v1;
}
if (v___y_2243_ == 0)
{
if (lean_obj_tag(v___y_2242_) == 1)
{
lean_object* v_val_2244_; 
lean_dec_ref(v_e_2232_);
v_val_2244_ = lean_ctor_get(v___y_2242_, 0);
lean_inc(v_val_2244_);
lean_dec_ref_known(v___y_2242_, 1);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2244_, v_a_2233_, v_a_2234_, v_a_2235_, v_a_2236_, v_a_2237_, v_a_2238_, v_a_2239_);
}
else
{
uint8_t v_tag_2247_; 
lean_dec(v___y_2242_);
v_tag_2247_ = 0;
struct lean_results_1 _res = {v_e_2232_, v_tag_2247_};
return _res;
}
}
else
{
uint8_t v_tag_2248_; 
lean_dec_ref(v_e_2232_);
v_tag_2248_ = 1;
struct lean_results_1 _res = {v___y_2242_, v_tag_2248_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(lean_object* v_e_2290_, uint8_t v_a_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_, lean_object* v_a_2294_, lean_object* v_a_2295_, lean_object* v_a_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v___y_2299_; uint8_t v___y_2300_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_2290_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
v___y_2299_ = _res.v0;
v___y_2300_ = _res.v1;
}
if (v___y_2300_ == 0)
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(v___y_2299_, v_a_2291_, v_a_2292_, v_a_2293_, v_a_2294_, v_a_2295_, v_a_2296_, v_a_2297_);
}
else
{
struct lean_results_1 _res = {v___y_2299_, v___y_2300_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(lean_object* v_e_2303_, uint8_t v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_){
_start:
{
lean_object* v___y_2312_; uint8_t v___y_2313_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceMatcher_x3f(v_e_2303_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
v___y_2312_ = _res.v0;
v___y_2313_ = _res.v1;
}
if (v___y_2313_ == 0)
{
if (lean_obj_tag(v___y_2312_) == 0)
{
lean_object* v_val_2314_; 
lean_dec_ref(v_e_2303_);
v_val_2314_ = lean_ctor_get(v___y_2312_, 0);
lean_inc_ref(v_val_2314_);
lean_dec_ref_known(v___y_2312_, 1);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2314_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
}
else
{
lean_object* v___y_2317_; uint8_t v___y_2318_; 
lean_dec(v___y_2312_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
v___y_2317_ = _res.v0;
v___y_2318_ = _res.v1;
}
if (v___y_2318_ == 0)
{
lean_object* v___y_2319_; uint8_t v___y_2320_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceMatcher_x3f(v___y_2317_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
v___y_2319_ = _res.v0;
v___y_2320_ = _res.v1;
}
if (v___y_2320_ == 0)
{
if (lean_obj_tag(v___y_2319_) == 0)
{
lean_object* v_val_2321_; 
lean_dec(v___y_2317_);
v_val_2321_ = lean_ctor_get(v___y_2319_, 0);
lean_inc_ref(v_val_2321_);
lean_dec_ref_known(v___y_2319_, 1);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2321_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_);
}
else
{
uint8_t v_tag_2324_; 
lean_dec(v___y_2319_);
v_tag_2324_ = 0;
struct lean_results_1 _res = {v___y_2317_, v_tag_2324_};
return _res;
}
}
else
{
uint8_t v_tag_2325_; 
lean_dec(v___y_2317_);
v_tag_2325_ = 1;
struct lean_results_1 _res = {v___y_2319_, v_tag_2325_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_2317_, v___y_2318_};
return _res;
}
}
}
else
{
uint8_t v_tag_2326_; 
lean_dec_ref(v_e_2303_);
v_tag_2326_ = 1;
struct lean_results_1 _res = {v___y_2312_, v_tag_2326_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(lean_object* v_e_2333_, uint8_t v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_){
_start:
{
uint8_t v___y_2343_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v___y_2348_; lean_object* v___y_2349_; lean_object* v___y_2353_; uint8_t v___y_2354_; 
lean_inc_ref(v_e_2333_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2333_, v_a_2338_);
v___y_2353_ = _res.v0;
v___y_2354_ = _res.v1;
}
if (v___y_2354_ == 0)
{
lean_object* v___x_2355_; uint8_t v___x_2356_; 
v___x_2355_ = l_Lean_Expr_cleanupAnnotations(v___y_2353_);
lean_dec(v___y_2353_);
v___x_2356_ = l_Lean_Expr_isApp(v___x_2355_);
if (v___x_2356_ == 0)
{
lean_dec_ref(v___x_2355_);
v___y_2343_ = v_a_2334_;
v___y_2344_ = v_a_2335_;
v___y_2345_ = v_a_2336_;
v___y_2346_ = v_a_2337_;
v___y_2347_ = v_a_2338_;
v___y_2348_ = v_a_2339_;
v___y_2349_ = v_a_2340_;
goto v___jp_2342_;
}
else
{
lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2357_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2355_);
v___x_2358_ = l_Lean_Expr_isApp(v___x_2357_);
if (v___x_2358_ == 0)
{
lean_dec_ref(v___x_2357_);
lean_dec_ref(v___x_2355_);
v___y_2343_ = v_a_2334_;
v___y_2344_ = v_a_2335_;
v___y_2345_ = v_a_2336_;
v___y_2346_ = v_a_2337_;
v___y_2347_ = v_a_2338_;
v___y_2348_ = v_a_2339_;
v___y_2349_ = v_a_2340_;
goto v___jp_2342_;
}
else
{
lean_object* v___x_2359_; lean_object* v___x_2360_; uint8_t v___x_2361_; 
v___x_2359_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2357_);
v___x_2360_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2361_ = l_Lean_Expr_isConstOf(v___x_2359_, v___x_2360_);
if (v___x_2361_ == 0)
{
lean_dec_ref(v___x_2359_);
lean_dec_ref(v___x_2357_);
lean_dec_ref(v___x_2355_);
v___y_2343_ = v_a_2334_;
v___y_2344_ = v_a_2335_;
v___y_2345_ = v_a_2336_;
v___y_2346_ = v_a_2337_;
v___y_2347_ = v_a_2338_;
v___y_2348_ = v_a_2339_;
v___y_2349_ = v_a_2340_;
goto v___jp_2342_;
}
else
{
lean_object* v_arg_2362_; lean_object* v_arg_2363_; 
v_arg_2362_ = lean_ctor_get(v___x_2355_, 1);
lean_inc_ref(v_arg_2362_);
lean_dec_ref(v___x_2355_);
v_arg_2363_ = lean_ctor_get(v___x_2357_, 1);
lean_inc_ref(v_arg_2363_);
lean_dec_ref(v___x_2357_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v___x_2359_, v_arg_2363_, v_arg_2362_, v_e_2333_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_, v_a_2338_, v_a_2339_, v_a_2340_);
}
}
}
}
else
{
lean_dec_ref(v_e_2333_);
struct lean_results_1 _res = {v___y_2353_, v___y_2354_};
return _res;
}
v___jp_2342_:
{
uint8_t v___x_2350_; 
v___x_2350_ = 0;
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v_e_2333_, v___x_2350_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(lean_object* v_f_2366_, lean_object* v_00_u03b1_2367_, lean_object* v_c_2368_, lean_object* v_inst_2369_, lean_object* v_a_2370_, lean_object* v_b_2371_, uint8_t v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_, lean_object* v_a_2376_, lean_object* v_a_2377_, lean_object* v_a_2378_){
_start:
{
lean_object* v___y_2380_; uint8_t v___y_2381_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_c_2368_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v___y_2380_ = _res.v0;
v___y_2381_ = _res.v1;
}
if (v___y_2381_ == 0)
{
uint8_t v___x_2382_; 
v___x_2382_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(v___y_2380_);
if (v___x_2382_ == 0)
{
uint8_t v___x_2383_; 
v___x_2383_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(v___y_2380_);
if (v___x_2383_ == 0)
{
lean_object* v___y_2384_; uint8_t v___y_2385_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_00_u03b1_2367_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v___y_2384_ = _res.v0;
v___y_2385_ = _res.v1;
}
if (v___y_2385_ == 0)
{
lean_object* v___y_2386_; uint8_t v___y_2387_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(v_inst_2369_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v___y_2387_ == 0)
{
lean_object* v___y_2388_; uint8_t v___y_2389_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2370_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v___y_2388_ = _res.v0;
v___y_2389_ = _res.v1;
}
if (v___y_2389_ == 0)
{
lean_object* v___y_2390_; uint8_t v___y_2391_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
if (v___y_2391_ == 0)
{
lean_object* v___x_2392_; uint8_t v_tag_2393_; 
v___x_2392_ = l_Lean_mkApp5(v_f_2366_, v___y_2384_, v___y_2380_, v___y_2386_, v___y_2388_, v___y_2390_);
v_tag_2393_ = 0;
struct lean_results_1 _res = {v___x_2392_, v_tag_2393_};
return _res;
}
else
{
lean_dec(v___y_2388_);
lean_dec(v___y_2386_);
lean_dec(v___y_2384_);
lean_dec(v___y_2380_);
lean_dec_ref(v_f_2366_);
struct lean_results_1 _res = {v___y_2390_, v___y_2391_};
return _res;
}
}
else
{
lean_dec(v___y_2386_);
lean_dec(v___y_2384_);
lean_dec(v___y_2380_);
lean_dec_ref(v_b_2371_);
lean_dec_ref(v_f_2366_);
struct lean_results_1 _res = {v___y_2388_, v___y_2389_};
return _res;
}
}
else
{
lean_dec(v___y_2384_);
lean_dec(v___y_2380_);
lean_dec_ref(v_b_2371_);
lean_dec_ref(v_a_2370_);
lean_dec_ref(v_f_2366_);
struct lean_results_1 _res = {v___y_2386_, v___y_2387_};
return _res;
}
}
else
{
lean_dec(v___y_2380_);
lean_dec_ref(v_b_2371_);
lean_dec_ref(v_a_2370_);
lean_dec_ref(v_inst_2369_);
lean_dec_ref(v_f_2366_);
struct lean_results_1 _res = {v___y_2384_, v___y_2385_};
return _res;
}
}
else
{
lean_dec(v___y_2380_);
lean_dec_ref(v_a_2370_);
lean_dec_ref(v_inst_2369_);
lean_dec_ref(v_00_u03b1_2367_);
lean_dec_ref(v_f_2366_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2371_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
}
}
else
{
lean_dec(v___y_2380_);
lean_dec_ref(v_b_2371_);
lean_dec_ref(v_inst_2369_);
lean_dec_ref(v_00_u03b1_2367_);
lean_dec_ref(v_f_2366_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2370_, v_a_2372_, v_a_2373_, v_a_2374_, v_a_2375_, v_a_2376_, v_a_2377_, v_a_2378_);
}
}
else
{
lean_dec_ref(v_b_2371_);
lean_dec_ref(v_a_2370_);
lean_dec_ref(v_inst_2369_);
lean_dec_ref(v_00_u03b1_2367_);
lean_dec_ref(v_f_2366_);
struct lean_results_1 _res = {v___y_2380_, v___y_2381_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(lean_object* v_f_2398_, lean_object* v_00_u03b1_2399_, lean_object* v_c_2400_, lean_object* v_a_2401_, lean_object* v_b_2402_, uint8_t v_a_2403_, lean_object* v_a_2404_, lean_object* v_a_2405_, lean_object* v_a_2406_, lean_object* v_a_2407_, lean_object* v_a_2408_, lean_object* v_a_2409_){
_start:
{
lean_object* v___y_2411_; uint8_t v___y_2412_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_c_2400_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
v___y_2411_ = _res.v0;
v___y_2412_ = _res.v1;
}
if (v___y_2412_ == 0)
{
uint8_t v___x_2413_; 
v___x_2413_ = l_Lean_Expr_isBoolTrue(v___y_2411_);
if (v___x_2413_ == 0)
{
uint8_t v___x_2414_; 
v___x_2414_ = l_Lean_Expr_isBoolFalse(v___y_2411_);
if (v___x_2414_ == 0)
{
lean_object* v___y_2415_; uint8_t v___y_2416_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_00_u03b1_2399_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
v___y_2415_ = _res.v0;
v___y_2416_ = _res.v1;
}
if (v___y_2416_ == 0)
{
lean_object* v___y_2417_; uint8_t v___y_2418_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2401_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_object* v___y_2419_; uint8_t v___y_2420_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
v___y_2419_ = _res.v0;
v___y_2420_ = _res.v1;
}
if (v___y_2420_ == 0)
{
lean_object* v___x_2421_; uint8_t v_tag_2422_; 
v___x_2421_ = l_Lean_mkApp4(v_f_2398_, v___y_2415_, v___y_2411_, v___y_2417_, v___y_2419_);
v_tag_2422_ = 0;
struct lean_results_1 _res = {v___x_2421_, v_tag_2422_};
return _res;
}
else
{
lean_dec(v___y_2417_);
lean_dec(v___y_2415_);
lean_dec(v___y_2411_);
lean_dec_ref(v_f_2398_);
struct lean_results_1 _res = {v___y_2419_, v___y_2420_};
return _res;
}
}
else
{
lean_dec(v___y_2415_);
lean_dec(v___y_2411_);
lean_dec_ref(v_b_2402_);
lean_dec_ref(v_f_2398_);
struct lean_results_1 _res = {v___y_2417_, v___y_2418_};
return _res;
}
}
else
{
lean_dec(v___y_2411_);
lean_dec_ref(v_b_2402_);
lean_dec_ref(v_a_2401_);
lean_dec_ref(v_f_2398_);
struct lean_results_1 _res = {v___y_2415_, v___y_2416_};
return _res;
}
}
else
{
lean_dec(v___y_2411_);
lean_dec_ref(v_a_2401_);
lean_dec_ref(v_00_u03b1_2399_);
lean_dec_ref(v_f_2398_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2402_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
}
}
else
{
lean_dec(v___y_2411_);
lean_dec_ref(v_b_2402_);
lean_dec_ref(v_00_u03b1_2399_);
lean_dec_ref(v_f_2398_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2401_, v_a_2403_, v_a_2404_, v_a_2405_, v_a_2406_, v_a_2407_, v_a_2408_, v_a_2409_);
}
}
else
{
lean_dec_ref(v_b_2402_);
lean_dec_ref(v_a_2401_);
lean_dec_ref(v_00_u03b1_2399_);
lean_dec_ref(v_f_2398_);
struct lean_results_1 _res = {v___y_2411_, v___y_2412_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(lean_object* v_e_2427_, uint8_t v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_){
_start:
{
lean_object* v___y_2437_; lean_object* v___y_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___y_2442_; uint8_t v___y_2443_; lean_object* v___y_2444_; uint8_t v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v___y_2463_; lean_object* v___y_2469_; uint8_t v___y_2470_; 
lean_inc_ref(v_e_2427_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2427_, v_a_2432_);
v___y_2469_ = _res.v0;
v___y_2470_ = _res.v1;
}
if (v___y_2470_ == 0)
{
lean_object* v___x_2471_; uint8_t v___x_2472_; 
v___x_2471_ = l_Lean_Expr_cleanupAnnotations(v___y_2469_);
lean_dec(v___y_2469_);
v___x_2472_ = l_Lean_Expr_isApp(v___x_2471_);
if (v___x_2472_ == 0)
{
lean_dec_ref(v___x_2471_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2473_; uint8_t v___x_2474_; 
v___x_2473_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2471_);
v___x_2474_ = l_Lean_Expr_isApp(v___x_2473_);
if (v___x_2474_ == 0)
{
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2475_; uint8_t v___x_2476_; 
v___x_2475_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2473_);
v___x_2476_ = l_Lean_Expr_isApp(v___x_2475_);
if (v___x_2476_ == 0)
{
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2477_; uint8_t v___x_2478_; 
v___x_2477_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2475_);
v___x_2478_ = l_Lean_Expr_isApp(v___x_2477_);
if (v___x_2478_ == 0)
{
lean_dec_ref(v___x_2477_);
lean_dec_ref(v___x_2475_);
lean_dec_ref(v___x_2473_);
lean_dec_ref(v___x_2471_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v_arg_2479_; lean_object* v_arg_2480_; lean_object* v_arg_2481_; lean_object* v_arg_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; uint8_t v___x_2485_; 
v_arg_2479_ = lean_ctor_get(v___x_2471_, 1);
lean_inc_ref(v_arg_2479_);
lean_dec_ref(v___x_2471_);
v_arg_2480_ = lean_ctor_get(v___x_2473_, 1);
lean_inc_ref(v_arg_2480_);
lean_dec_ref(v___x_2473_);
v_arg_2481_ = lean_ctor_get(v___x_2475_, 1);
lean_inc_ref(v_arg_2481_);
lean_dec_ref(v___x_2475_);
v_arg_2482_ = lean_ctor_get(v___x_2477_, 1);
lean_inc_ref(v_arg_2482_);
v___x_2483_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2477_);
lean_dec_ref(v___x_2477_);
v___x_2484_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1));
v___x_2485_ = l_Lean_Expr_isConstOf(v___x_2483_, v___x_2484_);
if (v___x_2485_ == 0)
{
uint8_t v___x_2486_; 
v___x_2486_ = l_Lean_Expr_isApp(v___x_2483_);
if (v___x_2486_ == 0)
{
lean_dec_ref(v___x_2483_);
lean_dec_ref(v_arg_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v___x_2487_; lean_object* v___x_2488_; uint8_t v___x_2489_; 
v___x_2487_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2483_);
v___x_2488_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3));
v___x_2489_ = l_Lean_Expr_isConstOf(v___x_2487_, v___x_2488_);
if (v___x_2489_ == 0)
{
lean_dec_ref(v___x_2487_);
lean_dec_ref(v___x_2483_);
lean_dec_ref(v_arg_2482_);
lean_dec_ref(v_arg_2481_);
lean_dec_ref(v_arg_2480_);
lean_dec_ref(v_arg_2479_);
v___y_2457_ = v_a_2428_;
v___y_2458_ = v_a_2429_;
v___y_2459_ = v_a_2430_;
v___y_2460_ = v_a_2431_;
v___y_2461_ = v_a_2432_;
v___y_2462_ = v_a_2433_;
v___y_2463_ = v_a_2434_;
goto v___jp_2456_;
}
else
{
lean_object* v_arg_2490_; 
lean_dec_ref(v_e_2427_);
v_arg_2490_ = lean_ctor_get(v___x_2483_, 1);
lean_inc_ref(v_arg_2490_);
lean_dec_ref(v___x_2483_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(v___x_2487_, v_arg_2490_, v_arg_2482_, v_arg_2481_, v_arg_2480_, v_arg_2479_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_);
}
}
}
else
{
lean_dec_ref(v_e_2427_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(v___x_2483_, v_arg_2482_, v_arg_2481_, v_arg_2480_, v_arg_2479_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_);
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_2427_);
struct lean_results_1 _res = {v___y_2469_, v___y_2470_};
return _res;
}
v___jp_2436_:
{
if (lean_ptr_tag(v___y_2440_) == 4)
{
lean_object* v_declName_2445_; lean_object* v___y_2446_; uint8_t v___y_2447_; 
v_declName_2445_ = lean_ctor_get(v___y_2440_, 0);
lean_inc(v_declName_2445_);
lean_dec_ref_known(v___y_2440_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_2445_, v___y_2441_);
v___y_2446_ = _res.v0;
v___y_2447_ = _res.v1;
}
if (v___y_2447_ == 0)
{
uint8_t v___x_2448_; 
v___x_2448_ = lean_unbox(v___y_2446_);
lean_dec(v___y_2446_);
if (v___x_2448_ == 0)
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_2427_, v___y_2443_, v___y_2442_, v___y_2438_, v___y_2437_, v___y_2444_, v___y_2439_, v___y_2441_);
}
else
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(v_e_2427_, v___y_2443_, v___y_2442_, v___y_2438_, v___y_2437_, v___y_2444_, v___y_2439_, v___y_2441_);
}
}
else
{
uint8_t v_tag_2453_; 
lean_dec_ref(v_e_2427_);
v_tag_2453_ = 1;
struct lean_results_1 _res = {v___y_2446_, v_tag_2453_};
return _res;
}
}
else
{
lean_dec_ref(v___y_2440_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_2427_, v___y_2443_, v___y_2442_, v___y_2438_, v___y_2437_, v___y_2444_, v___y_2439_, v___y_2441_);
}
}
v___jp_2456_:
{
lean_object* v___x_2464_; uint8_t v___x_2465_; 
v___x_2464_ = l_Lean_Expr_getAppFn(v_e_2427_);
v___x_2465_ = l_Lean_Expr_isLambda(v___x_2464_);
if (v___x_2465_ == 0)
{
v___y_2437_ = v___y_2460_;
v___y_2438_ = v___y_2459_;
v___y_2439_ = v___y_2462_;
v___y_2440_ = v___x_2464_;
v___y_2441_ = v___y_2463_;
v___y_2442_ = v___y_2458_;
v___y_2443_ = v___y_2457_;
v___y_2444_ = v___y_2461_;
goto v___jp_2436_;
}
else
{
if (v___y_2457_ == 0)
{
v___y_2437_ = v___y_2460_;
v___y_2438_ = v___y_2459_;
v___y_2439_ = v___y_2462_;
v___y_2440_ = v___x_2464_;
v___y_2441_ = v___y_2463_;
v___y_2442_ = v___y_2458_;
v___y_2443_ = v___y_2457_;
v___y_2444_ = v___y_2461_;
goto v___jp_2436_;
}
else
{
lean_object* v___x_2466_; 
lean_dec_ref(v___x_2464_);
v___x_2466_ = l_Lean_Expr_headBeta(v_e_2427_);
lean_dec_ref(v_e_2427_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_2466_, v___y_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_);
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3(void){
_start:
{
lean_object* v___x_2498_; lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2501_; lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2498_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2));
v___x_2499_ = lean_unsigned_to_nat(18u);
v___x_2500_ = lean_unsigned_to_nat(2017u);
v___x_2501_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1));
v___x_2502_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0));
v___x_2503_ = l_mkPanicMessageWithDecl(v___x_2502_, v___x_2501_, v___x_2500_, v___x_2499_, v___x_2498_);
return v___x_2503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(lean_object* v_e_2504_, uint8_t v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_){
_start:
{
lean_object* v___x_2513_; lean_object* v___y_2514_; uint8_t v___y_2515_; 
v___x_2513_ = l_Lean_Expr_projExpr_x21(v_e_2504_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_2513_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_);
v___y_2514_ = _res.v0;
v___y_2515_ = _res.v1;
}
if (v___y_2515_ == 0)
{
lean_object* v___y_2517_; 
if (lean_ptr_tag(v_e_2504_) == 11)
{
lean_object* v_typeName_2524_; lean_object* v_idx_2525_; lean_object* v_struct_2526_; size_t v___x_2527_; size_t v___x_2528_; uint8_t v___x_2529_; 
v_typeName_2524_ = lean_ctor_get(v_e_2504_, 0);
v_idx_2525_ = lean_ctor_get(v_e_2504_, 1);
v_struct_2526_ = lean_ctor_get(v_e_2504_, 2);
v___x_2527_ = lean_ptr_addr(v_struct_2526_);
v___x_2528_ = lean_ptr_addr(v___y_2514_);
v___x_2529_ = lean_usize_dec_eq(v___x_2527_, v___x_2528_);
if (v___x_2529_ == 0)
{
lean_object* v___x_2530_; 
lean_inc(v_idx_2525_);
lean_inc(v_typeName_2524_);
lean_dec_ref_known(v_e_2504_, 3);
v___x_2530_ = l_Lean_Expr_proj___override(v_typeName_2524_, v_idx_2525_, v___y_2514_);
v___y_2517_ = v___x_2530_;
goto v___jp_2516_;
}
else
{
lean_dec(v___y_2514_);
v___y_2517_ = v_e_2504_;
goto v___jp_2516_;
}
}
else
{
lean_object* v___x_2531_; lean_object* v___x_2532_; 
lean_dec(v___y_2514_);
lean_dec_ref(v_e_2504_);
v___x_2531_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3);
v___x_2532_ = l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(v___x_2531_);
v___y_2517_ = v___x_2532_;
goto v___jp_2516_;
}
v___jp_2516_:
{
lean_object* v___y_2518_; uint8_t v___y_2519_; 
lean_inc_ref(v___y_2517_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v___y_2517_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_);
v___y_2518_ = _res.v0;
v___y_2519_ = _res.v1;
}
if (v___y_2519_ == 0)
{
if (!lean_is_scalar(v___y_2518_))
{
lean_object* v_val_2521_; uint8_t v_tag_2522_; 
lean_dec_ref(v___y_2517_);
v_val_2521_ = lean_ctor_get(v___y_2518_, 0);
lean_inc(v_val_2521_);
lean_dec_ref_known(v___y_2518_, 1);
v_tag_2522_ = 0;
struct lean_results_1 _res = {v_val_2521_, v_tag_2522_};
return _res;
}
else
{
uint8_t v_tag_2520_; 
v_tag_2520_ = 0;
struct lean_results_1 _res = {v___y_2517_, v_tag_2520_};
return _res;
}
}
else
{
uint8_t v_tag_2523_; 
lean_dec_ref(v___y_2517_);
v_tag_2523_ = 1;
struct lean_results_1 _res = {v___y_2518_, v_tag_2523_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_2504_);
struct lean_results_1 _res = {v___y_2514_, v___y_2515_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(lean_object* v_e_2533_, uint8_t v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_){
_start:
{
switch(lean_ptr_tag(v_e_2533_))
{
case 7:
{
lean_object* v___x_2542_; 
v___x_2542_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
if (v_a_2534_ == 0)
{
lean_object* v___x_2543_; lean_object* v_canon_2544_; lean_object* v_cache_2545_; lean_object* v___x_2546_; 
v___x_2543_ = lean_st_ref_get(v_a_2536_);
v_canon_2544_ = lean_ctor_get(v___x_2543_, 11);
lean_inc_ref(v_canon_2544_);
lean_dec(v___x_2543_);
v_cache_2545_ = lean_ctor_get(v_canon_2544_, 0);
lean_inc_ref(v_cache_2545_);
lean_dec_ref(v_canon_2544_);
v___x_2546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2545_, v_e_2533_);
lean_dec_ref(v_cache_2545_);
if (lean_obj_tag(v___x_2546_) == 1)
{
lean_object* v_val_2547_; uint8_t v_tag_2548_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2547_ = lean_ctor_get(v___x_2546_, 0);
lean_inc(v_val_2547_);
lean_dec_ref_known(v___x_2546_, 1);
v_tag_2548_ = 0;
struct lean_results_1 _res = {v_val_2547_, v_tag_2548_};
return _res;
}
else
{
lean_object* v___y_2549_; uint8_t v___y_2550_; 
lean_dec(v___x_2546_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_2542_, v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2549_ = _res.v0;
v___y_2550_ = _res.v1;
}
if (v___y_2550_ == 0)
{
lean_object* v___x_2551_; lean_object* v_canon_2552_; lean_object* v_share_2553_; lean_object* v_maxFVar_2554_; lean_object* v_proofInstInfo_2555_; lean_object* v_proofInstInfoFVar_2556_; lean_object* v_letValue_2557_; lean_object* v_inferType_2558_; lean_object* v_getLevel_2559_; lean_object* v_congrInfo_2560_; lean_object* v_defEqI_2561_; lean_object* v_extensions_2562_; lean_object* v_issues_2563_; lean_object* v_instanceOverrides_2564_; uint8_t v_debug_2565_; lean_object* v___x_2567_; uint8_t v_isShared_2568_; uint8_t v_isSharedCheck_2584_; 
v___x_2551_ = lean_st_ref_take(v_a_2536_);
v_canon_2552_ = lean_ctor_get(v___x_2551_, 11);
v_share_2553_ = lean_ctor_get(v___x_2551_, 0);
v_maxFVar_2554_ = lean_ctor_get(v___x_2551_, 1);
v_proofInstInfo_2555_ = lean_ctor_get(v___x_2551_, 2);
v_proofInstInfoFVar_2556_ = lean_ctor_get(v___x_2551_, 3);
v_letValue_2557_ = lean_ctor_get(v___x_2551_, 4);
v_inferType_2558_ = lean_ctor_get(v___x_2551_, 5);
v_getLevel_2559_ = lean_ctor_get(v___x_2551_, 6);
v_congrInfo_2560_ = lean_ctor_get(v___x_2551_, 7);
v_defEqI_2561_ = lean_ctor_get(v___x_2551_, 8);
v_extensions_2562_ = lean_ctor_get(v___x_2551_, 9);
v_issues_2563_ = lean_ctor_get(v___x_2551_, 10);
v_instanceOverrides_2564_ = lean_ctor_get(v___x_2551_, 12);
v_debug_2565_ = lean_ctor_get_uint8(v___x_2551_, sizeof(void*)*13);
v_isSharedCheck_2584_ = !lean_is_exclusive(v___x_2551_);
if (v_isSharedCheck_2584_ == 0)
{
v___x_2567_ = v___x_2551_;
v_isShared_2568_ = v_isSharedCheck_2584_;
goto v_resetjp_2566_;
}
else
{
lean_inc(v_instanceOverrides_2564_);
lean_inc(v_canon_2552_);
lean_inc(v_issues_2563_);
lean_inc(v_extensions_2562_);
lean_inc(v_defEqI_2561_);
lean_inc(v_congrInfo_2560_);
lean_inc(v_getLevel_2559_);
lean_inc(v_inferType_2558_);
lean_inc(v_letValue_2557_);
lean_inc(v_proofInstInfoFVar_2556_);
lean_inc(v_proofInstInfo_2555_);
lean_inc(v_maxFVar_2554_);
lean_inc(v_share_2553_);
lean_dec(v___x_2551_);
v___x_2567_ = lean_box(0);
v_isShared_2568_ = v_isSharedCheck_2584_;
goto v_resetjp_2566_;
}
v_resetjp_2566_:
{
lean_object* v_cache_2569_; lean_object* v_cacheInType_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2583_; 
v_cache_2569_ = lean_ctor_get(v_canon_2552_, 0);
v_cacheInType_2570_ = lean_ctor_get(v_canon_2552_, 1);
v_isSharedCheck_2583_ = !lean_is_exclusive(v_canon_2552_);
if (v_isSharedCheck_2583_ == 0)
{
v___x_2572_ = v_canon_2552_;
v_isShared_2573_ = v_isSharedCheck_2583_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_cacheInType_2570_);
lean_inc(v_cache_2569_);
lean_dec(v_canon_2552_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2583_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2574_; lean_object* v___x_2576_; 
lean_inc(v___y_2549_);
v___x_2574_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2569_, v_e_2533_, v___y_2549_);
if (v_isShared_2573_ == 0)
{
lean_ctor_set(v___x_2572_, 0, v___x_2574_);
v___x_2576_ = v___x_2572_;
goto v_reusejp_2575_;
}
else
{
lean_object* v_reuseFailAlloc_2582_; 
v_reuseFailAlloc_2582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2582_, 0, v___x_2574_);
lean_ctor_set(v_reuseFailAlloc_2582_, 1, v_cacheInType_2570_);
v___x_2576_ = v_reuseFailAlloc_2582_;
goto v_reusejp_2575_;
}
v_reusejp_2575_:
{
lean_object* v___x_2578_; 
if (v_isShared_2568_ == 0)
{
lean_ctor_set(v___x_2567_, 11, v___x_2576_);
v___x_2578_ = v___x_2567_;
goto v_reusejp_2577_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v_share_2553_);
lean_ctor_set(v_reuseFailAlloc_2581_, 1, v_maxFVar_2554_);
lean_ctor_set(v_reuseFailAlloc_2581_, 2, v_proofInstInfo_2555_);
lean_ctor_set(v_reuseFailAlloc_2581_, 3, v_proofInstInfoFVar_2556_);
lean_ctor_set(v_reuseFailAlloc_2581_, 4, v_letValue_2557_);
lean_ctor_set(v_reuseFailAlloc_2581_, 5, v_inferType_2558_);
lean_ctor_set(v_reuseFailAlloc_2581_, 6, v_getLevel_2559_);
lean_ctor_set(v_reuseFailAlloc_2581_, 7, v_congrInfo_2560_);
lean_ctor_set(v_reuseFailAlloc_2581_, 8, v_defEqI_2561_);
lean_ctor_set(v_reuseFailAlloc_2581_, 9, v_extensions_2562_);
lean_ctor_set(v_reuseFailAlloc_2581_, 10, v_issues_2563_);
lean_ctor_set(v_reuseFailAlloc_2581_, 11, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2581_, 12, v_instanceOverrides_2564_);
lean_ctor_set_uint8(v_reuseFailAlloc_2581_, sizeof(void*)*13, v_debug_2565_);
v___x_2578_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2577_;
}
v_reusejp_2577_:
{
lean_object* v___x_2579_; uint8_t v_tag_2580_; 
v___x_2579_ = lean_st_ref_put(v_a_2536_, v___x_2578_);
v_tag_2580_ = 0;
struct lean_results_1 _res = {v___y_2549_, v_tag_2580_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2549_, v___y_2550_};
return _res;
}
}
}
else
{
lean_object* v___x_2585_; lean_object* v_canon_2586_; lean_object* v_cacheInType_2587_; lean_object* v___x_2588_; 
v___x_2585_ = lean_st_ref_get(v_a_2536_);
v_canon_2586_ = lean_ctor_get(v___x_2585_, 11);
lean_inc_ref(v_canon_2586_);
lean_dec(v___x_2585_);
v_cacheInType_2587_ = lean_ctor_get(v_canon_2586_, 1);
lean_inc_ref(v_cacheInType_2587_);
lean_dec_ref(v_canon_2586_);
v___x_2588_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2587_, v_e_2533_);
lean_dec_ref(v_cacheInType_2587_);
if (lean_obj_tag(v___x_2588_) == 1)
{
lean_object* v_val_2589_; uint8_t v_tag_2590_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2589_ = lean_ctor_get(v___x_2588_, 0);
lean_inc(v_val_2589_);
lean_dec_ref_known(v___x_2588_, 1);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v_val_2589_, v_tag_2590_};
return _res;
}
else
{
lean_object* v___y_2591_; uint8_t v___y_2592_; 
lean_dec(v___x_2588_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_2542_, v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2591_ = _res.v0;
v___y_2592_ = _res.v1;
}
if (v___y_2592_ == 0)
{
lean_object* v___x_2593_; lean_object* v_canon_2594_; lean_object* v_share_2595_; lean_object* v_maxFVar_2596_; lean_object* v_proofInstInfo_2597_; lean_object* v_proofInstInfoFVar_2598_; lean_object* v_letValue_2599_; lean_object* v_inferType_2600_; lean_object* v_getLevel_2601_; lean_object* v_congrInfo_2602_; lean_object* v_defEqI_2603_; lean_object* v_extensions_2604_; lean_object* v_issues_2605_; lean_object* v_instanceOverrides_2606_; uint8_t v_debug_2607_; lean_object* v___x_2609_; uint8_t v_isShared_2610_; uint8_t v_isSharedCheck_2626_; 
v___x_2593_ = lean_st_ref_take(v_a_2536_);
v_canon_2594_ = lean_ctor_get(v___x_2593_, 11);
v_share_2595_ = lean_ctor_get(v___x_2593_, 0);
v_maxFVar_2596_ = lean_ctor_get(v___x_2593_, 1);
v_proofInstInfo_2597_ = lean_ctor_get(v___x_2593_, 2);
v_proofInstInfoFVar_2598_ = lean_ctor_get(v___x_2593_, 3);
v_letValue_2599_ = lean_ctor_get(v___x_2593_, 4);
v_inferType_2600_ = lean_ctor_get(v___x_2593_, 5);
v_getLevel_2601_ = lean_ctor_get(v___x_2593_, 6);
v_congrInfo_2602_ = lean_ctor_get(v___x_2593_, 7);
v_defEqI_2603_ = lean_ctor_get(v___x_2593_, 8);
v_extensions_2604_ = lean_ctor_get(v___x_2593_, 9);
v_issues_2605_ = lean_ctor_get(v___x_2593_, 10);
v_instanceOverrides_2606_ = lean_ctor_get(v___x_2593_, 12);
v_debug_2607_ = lean_ctor_get_uint8(v___x_2593_, sizeof(void*)*13);
v_isSharedCheck_2626_ = !lean_is_exclusive(v___x_2593_);
if (v_isSharedCheck_2626_ == 0)
{
v___x_2609_ = v___x_2593_;
v_isShared_2610_ = v_isSharedCheck_2626_;
goto v_resetjp_2608_;
}
else
{
lean_inc(v_instanceOverrides_2606_);
lean_inc(v_canon_2594_);
lean_inc(v_issues_2605_);
lean_inc(v_extensions_2604_);
lean_inc(v_defEqI_2603_);
lean_inc(v_congrInfo_2602_);
lean_inc(v_getLevel_2601_);
lean_inc(v_inferType_2600_);
lean_inc(v_letValue_2599_);
lean_inc(v_proofInstInfoFVar_2598_);
lean_inc(v_proofInstInfo_2597_);
lean_inc(v_maxFVar_2596_);
lean_inc(v_share_2595_);
lean_dec(v___x_2593_);
v___x_2609_ = lean_box(0);
v_isShared_2610_ = v_isSharedCheck_2626_;
goto v_resetjp_2608_;
}
v_resetjp_2608_:
{
lean_object* v_cache_2611_; lean_object* v_cacheInType_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2625_; 
v_cache_2611_ = lean_ctor_get(v_canon_2594_, 0);
v_cacheInType_2612_ = lean_ctor_get(v_canon_2594_, 1);
v_isSharedCheck_2625_ = !lean_is_exclusive(v_canon_2594_);
if (v_isSharedCheck_2625_ == 0)
{
v___x_2614_ = v_canon_2594_;
v_isShared_2615_ = v_isSharedCheck_2625_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_cacheInType_2612_);
lean_inc(v_cache_2611_);
lean_dec(v_canon_2594_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2625_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2616_; lean_object* v___x_2618_; 
lean_inc(v___y_2591_);
v___x_2616_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2612_, v_e_2533_, v___y_2591_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 1, v___x_2616_);
v___x_2618_ = v___x_2614_;
goto v_reusejp_2617_;
}
else
{
lean_object* v_reuseFailAlloc_2624_; 
v_reuseFailAlloc_2624_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2624_, 0, v_cache_2611_);
lean_ctor_set(v_reuseFailAlloc_2624_, 1, v___x_2616_);
v___x_2618_ = v_reuseFailAlloc_2624_;
goto v_reusejp_2617_;
}
v_reusejp_2617_:
{
lean_object* v___x_2620_; 
if (v_isShared_2610_ == 0)
{
lean_ctor_set(v___x_2609_, 11, v___x_2618_);
v___x_2620_ = v___x_2609_;
goto v_reusejp_2619_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v_share_2595_);
lean_ctor_set(v_reuseFailAlloc_2623_, 1, v_maxFVar_2596_);
lean_ctor_set(v_reuseFailAlloc_2623_, 2, v_proofInstInfo_2597_);
lean_ctor_set(v_reuseFailAlloc_2623_, 3, v_proofInstInfoFVar_2598_);
lean_ctor_set(v_reuseFailAlloc_2623_, 4, v_letValue_2599_);
lean_ctor_set(v_reuseFailAlloc_2623_, 5, v_inferType_2600_);
lean_ctor_set(v_reuseFailAlloc_2623_, 6, v_getLevel_2601_);
lean_ctor_set(v_reuseFailAlloc_2623_, 7, v_congrInfo_2602_);
lean_ctor_set(v_reuseFailAlloc_2623_, 8, v_defEqI_2603_);
lean_ctor_set(v_reuseFailAlloc_2623_, 9, v_extensions_2604_);
lean_ctor_set(v_reuseFailAlloc_2623_, 10, v_issues_2605_);
lean_ctor_set(v_reuseFailAlloc_2623_, 11, v___x_2618_);
lean_ctor_set(v_reuseFailAlloc_2623_, 12, v_instanceOverrides_2606_);
lean_ctor_set_uint8(v_reuseFailAlloc_2623_, sizeof(void*)*13, v_debug_2607_);
v___x_2620_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2619_;
}
v_reusejp_2619_:
{
lean_object* v___x_2621_; uint8_t v_tag_2622_; 
v___x_2621_ = lean_st_ref_put(v_a_2536_, v___x_2620_);
v_tag_2622_ = 0;
struct lean_results_1 _res = {v___y_2591_, v_tag_2622_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2591_, v___y_2592_};
return _res;
}
}
}
}
case 6:
{
if (v_a_2534_ == 0)
{
lean_object* v___x_2627_; lean_object* v_canon_2628_; lean_object* v_cache_2629_; lean_object* v___x_2630_; 
v___x_2627_ = lean_st_ref_get(v_a_2536_);
v_canon_2628_ = lean_ctor_get(v___x_2627_, 11);
lean_inc_ref(v_canon_2628_);
lean_dec(v___x_2627_);
v_cache_2629_ = lean_ctor_get(v_canon_2628_, 0);
lean_inc_ref(v_cache_2629_);
lean_dec_ref(v_canon_2628_);
v___x_2630_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2629_, v_e_2533_);
lean_dec_ref(v_cache_2629_);
if (lean_obj_tag(v___x_2630_) == 1)
{
lean_object* v_val_2631_; uint8_t v_tag_2632_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2631_ = lean_ctor_get(v___x_2630_, 0);
lean_inc(v_val_2631_);
lean_dec_ref_known(v___x_2630_, 1);
v_tag_2632_ = 0;
struct lean_results_1 _res = {v_val_2631_, v_tag_2632_};
return _res;
}
else
{
lean_object* v___y_2633_; uint8_t v___y_2634_; 
lean_dec(v___x_2630_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2633_ = _res.v0;
v___y_2634_ = _res.v1;
}
if (v___y_2634_ == 0)
{
lean_object* v___x_2635_; lean_object* v_canon_2636_; lean_object* v_share_2637_; lean_object* v_maxFVar_2638_; lean_object* v_proofInstInfo_2639_; lean_object* v_proofInstInfoFVar_2640_; lean_object* v_letValue_2641_; lean_object* v_inferType_2642_; lean_object* v_getLevel_2643_; lean_object* v_congrInfo_2644_; lean_object* v_defEqI_2645_; lean_object* v_extensions_2646_; lean_object* v_issues_2647_; lean_object* v_instanceOverrides_2648_; uint8_t v_debug_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2668_; 
v___x_2635_ = lean_st_ref_take(v_a_2536_);
v_canon_2636_ = lean_ctor_get(v___x_2635_, 11);
v_share_2637_ = lean_ctor_get(v___x_2635_, 0);
v_maxFVar_2638_ = lean_ctor_get(v___x_2635_, 1);
v_proofInstInfo_2639_ = lean_ctor_get(v___x_2635_, 2);
v_proofInstInfoFVar_2640_ = lean_ctor_get(v___x_2635_, 3);
v_letValue_2641_ = lean_ctor_get(v___x_2635_, 4);
v_inferType_2642_ = lean_ctor_get(v___x_2635_, 5);
v_getLevel_2643_ = lean_ctor_get(v___x_2635_, 6);
v_congrInfo_2644_ = lean_ctor_get(v___x_2635_, 7);
v_defEqI_2645_ = lean_ctor_get(v___x_2635_, 8);
v_extensions_2646_ = lean_ctor_get(v___x_2635_, 9);
v_issues_2647_ = lean_ctor_get(v___x_2635_, 10);
v_instanceOverrides_2648_ = lean_ctor_get(v___x_2635_, 12);
v_debug_2649_ = lean_ctor_get_uint8(v___x_2635_, sizeof(void*)*13);
v_isSharedCheck_2668_ = !lean_is_exclusive(v___x_2635_);
if (v_isSharedCheck_2668_ == 0)
{
v___x_2651_ = v___x_2635_;
v_isShared_2652_ = v_isSharedCheck_2668_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_instanceOverrides_2648_);
lean_inc(v_canon_2636_);
lean_inc(v_issues_2647_);
lean_inc(v_extensions_2646_);
lean_inc(v_defEqI_2645_);
lean_inc(v_congrInfo_2644_);
lean_inc(v_getLevel_2643_);
lean_inc(v_inferType_2642_);
lean_inc(v_letValue_2641_);
lean_inc(v_proofInstInfoFVar_2640_);
lean_inc(v_proofInstInfo_2639_);
lean_inc(v_maxFVar_2638_);
lean_inc(v_share_2637_);
lean_dec(v___x_2635_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2668_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v_cache_2653_; lean_object* v_cacheInType_2654_; lean_object* v___x_2656_; uint8_t v_isShared_2657_; uint8_t v_isSharedCheck_2667_; 
v_cache_2653_ = lean_ctor_get(v_canon_2636_, 0);
v_cacheInType_2654_ = lean_ctor_get(v_canon_2636_, 1);
v_isSharedCheck_2667_ = !lean_is_exclusive(v_canon_2636_);
if (v_isSharedCheck_2667_ == 0)
{
v___x_2656_ = v_canon_2636_;
v_isShared_2657_ = v_isSharedCheck_2667_;
goto v_resetjp_2655_;
}
else
{
lean_inc(v_cacheInType_2654_);
lean_inc(v_cache_2653_);
lean_dec(v_canon_2636_);
v___x_2656_ = lean_box(0);
v_isShared_2657_ = v_isSharedCheck_2667_;
goto v_resetjp_2655_;
}
v_resetjp_2655_:
{
lean_object* v___x_2658_; lean_object* v___x_2660_; 
lean_inc(v___y_2633_);
v___x_2658_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2653_, v_e_2533_, v___y_2633_);
if (v_isShared_2657_ == 0)
{
lean_ctor_set(v___x_2656_, 0, v___x_2658_);
v___x_2660_ = v___x_2656_;
goto v_reusejp_2659_;
}
else
{
lean_object* v_reuseFailAlloc_2666_; 
v_reuseFailAlloc_2666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2666_, 0, v___x_2658_);
lean_ctor_set(v_reuseFailAlloc_2666_, 1, v_cacheInType_2654_);
v___x_2660_ = v_reuseFailAlloc_2666_;
goto v_reusejp_2659_;
}
v_reusejp_2659_:
{
lean_object* v___x_2662_; 
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 11, v___x_2660_);
v___x_2662_ = v___x_2651_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2665_; 
v_reuseFailAlloc_2665_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2665_, 0, v_share_2637_);
lean_ctor_set(v_reuseFailAlloc_2665_, 1, v_maxFVar_2638_);
lean_ctor_set(v_reuseFailAlloc_2665_, 2, v_proofInstInfo_2639_);
lean_ctor_set(v_reuseFailAlloc_2665_, 3, v_proofInstInfoFVar_2640_);
lean_ctor_set(v_reuseFailAlloc_2665_, 4, v_letValue_2641_);
lean_ctor_set(v_reuseFailAlloc_2665_, 5, v_inferType_2642_);
lean_ctor_set(v_reuseFailAlloc_2665_, 6, v_getLevel_2643_);
lean_ctor_set(v_reuseFailAlloc_2665_, 7, v_congrInfo_2644_);
lean_ctor_set(v_reuseFailAlloc_2665_, 8, v_defEqI_2645_);
lean_ctor_set(v_reuseFailAlloc_2665_, 9, v_extensions_2646_);
lean_ctor_set(v_reuseFailAlloc_2665_, 10, v_issues_2647_);
lean_ctor_set(v_reuseFailAlloc_2665_, 11, v___x_2660_);
lean_ctor_set(v_reuseFailAlloc_2665_, 12, v_instanceOverrides_2648_);
lean_ctor_set_uint8(v_reuseFailAlloc_2665_, sizeof(void*)*13, v_debug_2649_);
v___x_2662_ = v_reuseFailAlloc_2665_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
lean_object* v___x_2663_; uint8_t v_tag_2664_; 
v___x_2663_ = lean_st_ref_put(v_a_2536_, v___x_2662_);
v_tag_2664_ = 0;
struct lean_results_1 _res = {v___y_2633_, v_tag_2664_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2633_, v___y_2634_};
return _res;
}
}
}
else
{
lean_object* v___x_2669_; lean_object* v_canon_2670_; lean_object* v_cacheInType_2671_; lean_object* v___x_2672_; 
v___x_2669_ = lean_st_ref_get(v_a_2536_);
v_canon_2670_ = lean_ctor_get(v___x_2669_, 11);
lean_inc_ref(v_canon_2670_);
lean_dec(v___x_2669_);
v_cacheInType_2671_ = lean_ctor_get(v_canon_2670_, 1);
lean_inc_ref(v_cacheInType_2671_);
lean_dec_ref(v_canon_2670_);
v___x_2672_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2671_, v_e_2533_);
lean_dec_ref(v_cacheInType_2671_);
if (lean_obj_tag(v___x_2672_) == 1)
{
lean_object* v_val_2673_; uint8_t v_tag_2674_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_val_2673_);
lean_dec_ref_known(v___x_2672_, 1);
v_tag_2674_ = 0;
struct lean_results_1 _res = {v_val_2673_, v_tag_2674_};
return _res;
}
else
{
lean_object* v___y_2675_; uint8_t v___y_2676_; 
lean_dec(v___x_2672_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2675_ = _res.v0;
v___y_2676_ = _res.v1;
}
if (v___y_2676_ == 0)
{
lean_object* v___x_2677_; lean_object* v_canon_2678_; lean_object* v_share_2679_; lean_object* v_maxFVar_2680_; lean_object* v_proofInstInfo_2681_; lean_object* v_proofInstInfoFVar_2682_; lean_object* v_letValue_2683_; lean_object* v_inferType_2684_; lean_object* v_getLevel_2685_; lean_object* v_congrInfo_2686_; lean_object* v_defEqI_2687_; lean_object* v_extensions_2688_; lean_object* v_issues_2689_; lean_object* v_instanceOverrides_2690_; uint8_t v_debug_2691_; lean_object* v___x_2693_; uint8_t v_isShared_2694_; uint8_t v_isSharedCheck_2710_; 
v___x_2677_ = lean_st_ref_take(v_a_2536_);
v_canon_2678_ = lean_ctor_get(v___x_2677_, 11);
v_share_2679_ = lean_ctor_get(v___x_2677_, 0);
v_maxFVar_2680_ = lean_ctor_get(v___x_2677_, 1);
v_proofInstInfo_2681_ = lean_ctor_get(v___x_2677_, 2);
v_proofInstInfoFVar_2682_ = lean_ctor_get(v___x_2677_, 3);
v_letValue_2683_ = lean_ctor_get(v___x_2677_, 4);
v_inferType_2684_ = lean_ctor_get(v___x_2677_, 5);
v_getLevel_2685_ = lean_ctor_get(v___x_2677_, 6);
v_congrInfo_2686_ = lean_ctor_get(v___x_2677_, 7);
v_defEqI_2687_ = lean_ctor_get(v___x_2677_, 8);
v_extensions_2688_ = lean_ctor_get(v___x_2677_, 9);
v_issues_2689_ = lean_ctor_get(v___x_2677_, 10);
v_instanceOverrides_2690_ = lean_ctor_get(v___x_2677_, 12);
v_debug_2691_ = lean_ctor_get_uint8(v___x_2677_, sizeof(void*)*13);
v_isSharedCheck_2710_ = !lean_is_exclusive(v___x_2677_);
if (v_isSharedCheck_2710_ == 0)
{
v___x_2693_ = v___x_2677_;
v_isShared_2694_ = v_isSharedCheck_2710_;
goto v_resetjp_2692_;
}
else
{
lean_inc(v_instanceOverrides_2690_);
lean_inc(v_canon_2678_);
lean_inc(v_issues_2689_);
lean_inc(v_extensions_2688_);
lean_inc(v_defEqI_2687_);
lean_inc(v_congrInfo_2686_);
lean_inc(v_getLevel_2685_);
lean_inc(v_inferType_2684_);
lean_inc(v_letValue_2683_);
lean_inc(v_proofInstInfoFVar_2682_);
lean_inc(v_proofInstInfo_2681_);
lean_inc(v_maxFVar_2680_);
lean_inc(v_share_2679_);
lean_dec(v___x_2677_);
v___x_2693_ = lean_box(0);
v_isShared_2694_ = v_isSharedCheck_2710_;
goto v_resetjp_2692_;
}
v_resetjp_2692_:
{
lean_object* v_cache_2695_; lean_object* v_cacheInType_2696_; lean_object* v___x_2698_; uint8_t v_isShared_2699_; uint8_t v_isSharedCheck_2709_; 
v_cache_2695_ = lean_ctor_get(v_canon_2678_, 0);
v_cacheInType_2696_ = lean_ctor_get(v_canon_2678_, 1);
v_isSharedCheck_2709_ = !lean_is_exclusive(v_canon_2678_);
if (v_isSharedCheck_2709_ == 0)
{
v___x_2698_ = v_canon_2678_;
v_isShared_2699_ = v_isSharedCheck_2709_;
goto v_resetjp_2697_;
}
else
{
lean_inc(v_cacheInType_2696_);
lean_inc(v_cache_2695_);
lean_dec(v_canon_2678_);
v___x_2698_ = lean_box(0);
v_isShared_2699_ = v_isSharedCheck_2709_;
goto v_resetjp_2697_;
}
v_resetjp_2697_:
{
lean_object* v___x_2700_; lean_object* v___x_2702_; 
lean_inc(v___y_2675_);
v___x_2700_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2696_, v_e_2533_, v___y_2675_);
if (v_isShared_2699_ == 0)
{
lean_ctor_set(v___x_2698_, 1, v___x_2700_);
v___x_2702_ = v___x_2698_;
goto v_reusejp_2701_;
}
else
{
lean_object* v_reuseFailAlloc_2708_; 
v_reuseFailAlloc_2708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2708_, 0, v_cache_2695_);
lean_ctor_set(v_reuseFailAlloc_2708_, 1, v___x_2700_);
v___x_2702_ = v_reuseFailAlloc_2708_;
goto v_reusejp_2701_;
}
v_reusejp_2701_:
{
lean_object* v___x_2704_; 
if (v_isShared_2694_ == 0)
{
lean_ctor_set(v___x_2693_, 11, v___x_2702_);
v___x_2704_ = v___x_2693_;
goto v_reusejp_2703_;
}
else
{
lean_object* v_reuseFailAlloc_2707_; 
v_reuseFailAlloc_2707_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2707_, 0, v_share_2679_);
lean_ctor_set(v_reuseFailAlloc_2707_, 1, v_maxFVar_2680_);
lean_ctor_set(v_reuseFailAlloc_2707_, 2, v_proofInstInfo_2681_);
lean_ctor_set(v_reuseFailAlloc_2707_, 3, v_proofInstInfoFVar_2682_);
lean_ctor_set(v_reuseFailAlloc_2707_, 4, v_letValue_2683_);
lean_ctor_set(v_reuseFailAlloc_2707_, 5, v_inferType_2684_);
lean_ctor_set(v_reuseFailAlloc_2707_, 6, v_getLevel_2685_);
lean_ctor_set(v_reuseFailAlloc_2707_, 7, v_congrInfo_2686_);
lean_ctor_set(v_reuseFailAlloc_2707_, 8, v_defEqI_2687_);
lean_ctor_set(v_reuseFailAlloc_2707_, 9, v_extensions_2688_);
lean_ctor_set(v_reuseFailAlloc_2707_, 10, v_issues_2689_);
lean_ctor_set(v_reuseFailAlloc_2707_, 11, v___x_2702_);
lean_ctor_set(v_reuseFailAlloc_2707_, 12, v_instanceOverrides_2690_);
lean_ctor_set_uint8(v_reuseFailAlloc_2707_, sizeof(void*)*13, v_debug_2691_);
v___x_2704_ = v_reuseFailAlloc_2707_;
goto v_reusejp_2703_;
}
v_reusejp_2703_:
{
lean_object* v___x_2705_; uint8_t v_tag_2706_; 
v___x_2705_ = lean_st_ref_put(v_a_2536_, v___x_2704_);
v_tag_2706_ = 0;
struct lean_results_1 _res = {v___y_2675_, v_tag_2706_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2675_, v___y_2676_};
return _res;
}
}
}
}
case 8:
{
lean_object* v___x_2711_; 
v___x_2711_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0));
if (v_a_2534_ == 0)
{
lean_object* v___x_2712_; lean_object* v_canon_2713_; lean_object* v_cache_2714_; lean_object* v___x_2715_; 
v___x_2712_ = lean_st_ref_get(v_a_2536_);
v_canon_2713_ = lean_ctor_get(v___x_2712_, 11);
lean_inc_ref(v_canon_2713_);
lean_dec(v___x_2712_);
v_cache_2714_ = lean_ctor_get(v_canon_2713_, 0);
lean_inc_ref(v_cache_2714_);
lean_dec_ref(v_canon_2713_);
v___x_2715_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2714_, v_e_2533_);
lean_dec_ref(v_cache_2714_);
if (lean_obj_tag(v___x_2715_) == 1)
{
lean_object* v_val_2716_; uint8_t v_tag_2717_; 
lean_dec_ref_known(v_e_2533_, 4);
v_val_2716_ = lean_ctor_get(v___x_2715_, 0);
lean_inc(v_val_2716_);
lean_dec_ref_known(v___x_2715_, 1);
v_tag_2717_ = 0;
struct lean_results_1 _res = {v_val_2716_, v_tag_2717_};
return _res;
}
else
{
lean_object* v___y_2718_; uint8_t v___y_2719_; 
lean_dec(v___x_2715_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_2711_, v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2718_ = _res.v0;
v___y_2719_ = _res.v1;
}
if (v___y_2719_ == 0)
{
lean_object* v___x_2720_; lean_object* v_canon_2721_; lean_object* v_share_2722_; lean_object* v_maxFVar_2723_; lean_object* v_proofInstInfo_2724_; lean_object* v_proofInstInfoFVar_2725_; lean_object* v_letValue_2726_; lean_object* v_inferType_2727_; lean_object* v_getLevel_2728_; lean_object* v_congrInfo_2729_; lean_object* v_defEqI_2730_; lean_object* v_extensions_2731_; lean_object* v_issues_2732_; lean_object* v_instanceOverrides_2733_; uint8_t v_debug_2734_; lean_object* v___x_2736_; uint8_t v_isShared_2737_; uint8_t v_isSharedCheck_2753_; 
v___x_2720_ = lean_st_ref_take(v_a_2536_);
v_canon_2721_ = lean_ctor_get(v___x_2720_, 11);
v_share_2722_ = lean_ctor_get(v___x_2720_, 0);
v_maxFVar_2723_ = lean_ctor_get(v___x_2720_, 1);
v_proofInstInfo_2724_ = lean_ctor_get(v___x_2720_, 2);
v_proofInstInfoFVar_2725_ = lean_ctor_get(v___x_2720_, 3);
v_letValue_2726_ = lean_ctor_get(v___x_2720_, 4);
v_inferType_2727_ = lean_ctor_get(v___x_2720_, 5);
v_getLevel_2728_ = lean_ctor_get(v___x_2720_, 6);
v_congrInfo_2729_ = lean_ctor_get(v___x_2720_, 7);
v_defEqI_2730_ = lean_ctor_get(v___x_2720_, 8);
v_extensions_2731_ = lean_ctor_get(v___x_2720_, 9);
v_issues_2732_ = lean_ctor_get(v___x_2720_, 10);
v_instanceOverrides_2733_ = lean_ctor_get(v___x_2720_, 12);
v_debug_2734_ = lean_ctor_get_uint8(v___x_2720_, sizeof(void*)*13);
v_isSharedCheck_2753_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2753_ == 0)
{
v___x_2736_ = v___x_2720_;
v_isShared_2737_ = v_isSharedCheck_2753_;
goto v_resetjp_2735_;
}
else
{
lean_inc(v_instanceOverrides_2733_);
lean_inc(v_canon_2721_);
lean_inc(v_issues_2732_);
lean_inc(v_extensions_2731_);
lean_inc(v_defEqI_2730_);
lean_inc(v_congrInfo_2729_);
lean_inc(v_getLevel_2728_);
lean_inc(v_inferType_2727_);
lean_inc(v_letValue_2726_);
lean_inc(v_proofInstInfoFVar_2725_);
lean_inc(v_proofInstInfo_2724_);
lean_inc(v_maxFVar_2723_);
lean_inc(v_share_2722_);
lean_dec(v___x_2720_);
v___x_2736_ = lean_box(0);
v_isShared_2737_ = v_isSharedCheck_2753_;
goto v_resetjp_2735_;
}
v_resetjp_2735_:
{
lean_object* v_cache_2738_; lean_object* v_cacheInType_2739_; lean_object* v___x_2741_; uint8_t v_isShared_2742_; uint8_t v_isSharedCheck_2752_; 
v_cache_2738_ = lean_ctor_get(v_canon_2721_, 0);
v_cacheInType_2739_ = lean_ctor_get(v_canon_2721_, 1);
v_isSharedCheck_2752_ = !lean_is_exclusive(v_canon_2721_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2741_ = v_canon_2721_;
v_isShared_2742_ = v_isSharedCheck_2752_;
goto v_resetjp_2740_;
}
else
{
lean_inc(v_cacheInType_2739_);
lean_inc(v_cache_2738_);
lean_dec(v_canon_2721_);
v___x_2741_ = lean_box(0);
v_isShared_2742_ = v_isSharedCheck_2752_;
goto v_resetjp_2740_;
}
v_resetjp_2740_:
{
lean_object* v___x_2743_; lean_object* v___x_2745_; 
lean_inc(v___y_2718_);
v___x_2743_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2738_, v_e_2533_, v___y_2718_);
if (v_isShared_2742_ == 0)
{
lean_ctor_set(v___x_2741_, 0, v___x_2743_);
v___x_2745_ = v___x_2741_;
goto v_reusejp_2744_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v___x_2743_);
lean_ctor_set(v_reuseFailAlloc_2751_, 1, v_cacheInType_2739_);
v___x_2745_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2744_;
}
v_reusejp_2744_:
{
lean_object* v___x_2747_; 
if (v_isShared_2737_ == 0)
{
lean_ctor_set(v___x_2736_, 11, v___x_2745_);
v___x_2747_ = v___x_2736_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v_share_2722_);
lean_ctor_set(v_reuseFailAlloc_2750_, 1, v_maxFVar_2723_);
lean_ctor_set(v_reuseFailAlloc_2750_, 2, v_proofInstInfo_2724_);
lean_ctor_set(v_reuseFailAlloc_2750_, 3, v_proofInstInfoFVar_2725_);
lean_ctor_set(v_reuseFailAlloc_2750_, 4, v_letValue_2726_);
lean_ctor_set(v_reuseFailAlloc_2750_, 5, v_inferType_2727_);
lean_ctor_set(v_reuseFailAlloc_2750_, 6, v_getLevel_2728_);
lean_ctor_set(v_reuseFailAlloc_2750_, 7, v_congrInfo_2729_);
lean_ctor_set(v_reuseFailAlloc_2750_, 8, v_defEqI_2730_);
lean_ctor_set(v_reuseFailAlloc_2750_, 9, v_extensions_2731_);
lean_ctor_set(v_reuseFailAlloc_2750_, 10, v_issues_2732_);
lean_ctor_set(v_reuseFailAlloc_2750_, 11, v___x_2745_);
lean_ctor_set(v_reuseFailAlloc_2750_, 12, v_instanceOverrides_2733_);
lean_ctor_set_uint8(v_reuseFailAlloc_2750_, sizeof(void*)*13, v_debug_2734_);
v___x_2747_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
lean_object* v___x_2748_; uint8_t v_tag_2749_; 
v___x_2748_ = lean_st_ref_put(v_a_2536_, v___x_2747_);
v_tag_2749_ = 0;
struct lean_results_1 _res = {v___y_2718_, v_tag_2749_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 4);
struct lean_results_1 _res = {v___y_2718_, v___y_2719_};
return _res;
}
}
}
else
{
lean_object* v___x_2754_; lean_object* v_canon_2755_; lean_object* v_cacheInType_2756_; lean_object* v___x_2757_; 
v___x_2754_ = lean_st_ref_get(v_a_2536_);
v_canon_2755_ = lean_ctor_get(v___x_2754_, 11);
lean_inc_ref(v_canon_2755_);
lean_dec(v___x_2754_);
v_cacheInType_2756_ = lean_ctor_get(v_canon_2755_, 1);
lean_inc_ref(v_cacheInType_2756_);
lean_dec_ref(v_canon_2755_);
v___x_2757_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2756_, v_e_2533_);
lean_dec_ref(v_cacheInType_2756_);
if (lean_obj_tag(v___x_2757_) == 1)
{
lean_object* v_val_2758_; uint8_t v_tag_2759_; 
lean_dec_ref_known(v_e_2533_, 4);
v_val_2758_ = lean_ctor_get(v___x_2757_, 0);
lean_inc(v_val_2758_);
lean_dec_ref_known(v___x_2757_, 1);
v_tag_2759_ = 0;
struct lean_results_1 _res = {v_val_2758_, v_tag_2759_};
return _res;
}
else
{
lean_object* v___y_2760_; uint8_t v___y_2761_; 
lean_dec(v___x_2757_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_2711_, v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2760_ = _res.v0;
v___y_2761_ = _res.v1;
}
if (v___y_2761_ == 0)
{
lean_object* v___x_2762_; lean_object* v_canon_2763_; lean_object* v_share_2764_; lean_object* v_maxFVar_2765_; lean_object* v_proofInstInfo_2766_; lean_object* v_proofInstInfoFVar_2767_; lean_object* v_letValue_2768_; lean_object* v_inferType_2769_; lean_object* v_getLevel_2770_; lean_object* v_congrInfo_2771_; lean_object* v_defEqI_2772_; lean_object* v_extensions_2773_; lean_object* v_issues_2774_; lean_object* v_instanceOverrides_2775_; uint8_t v_debug_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2795_; 
v___x_2762_ = lean_st_ref_take(v_a_2536_);
v_canon_2763_ = lean_ctor_get(v___x_2762_, 11);
v_share_2764_ = lean_ctor_get(v___x_2762_, 0);
v_maxFVar_2765_ = lean_ctor_get(v___x_2762_, 1);
v_proofInstInfo_2766_ = lean_ctor_get(v___x_2762_, 2);
v_proofInstInfoFVar_2767_ = lean_ctor_get(v___x_2762_, 3);
v_letValue_2768_ = lean_ctor_get(v___x_2762_, 4);
v_inferType_2769_ = lean_ctor_get(v___x_2762_, 5);
v_getLevel_2770_ = lean_ctor_get(v___x_2762_, 6);
v_congrInfo_2771_ = lean_ctor_get(v___x_2762_, 7);
v_defEqI_2772_ = lean_ctor_get(v___x_2762_, 8);
v_extensions_2773_ = lean_ctor_get(v___x_2762_, 9);
v_issues_2774_ = lean_ctor_get(v___x_2762_, 10);
v_instanceOverrides_2775_ = lean_ctor_get(v___x_2762_, 12);
v_debug_2776_ = lean_ctor_get_uint8(v___x_2762_, sizeof(void*)*13);
v_isSharedCheck_2795_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2795_ == 0)
{
v___x_2778_ = v___x_2762_;
v_isShared_2779_ = v_isSharedCheck_2795_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_instanceOverrides_2775_);
lean_inc(v_canon_2763_);
lean_inc(v_issues_2774_);
lean_inc(v_extensions_2773_);
lean_inc(v_defEqI_2772_);
lean_inc(v_congrInfo_2771_);
lean_inc(v_getLevel_2770_);
lean_inc(v_inferType_2769_);
lean_inc(v_letValue_2768_);
lean_inc(v_proofInstInfoFVar_2767_);
lean_inc(v_proofInstInfo_2766_);
lean_inc(v_maxFVar_2765_);
lean_inc(v_share_2764_);
lean_dec(v___x_2762_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2795_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v_cache_2780_; lean_object* v_cacheInType_2781_; lean_object* v___x_2783_; uint8_t v_isShared_2784_; uint8_t v_isSharedCheck_2794_; 
v_cache_2780_ = lean_ctor_get(v_canon_2763_, 0);
v_cacheInType_2781_ = lean_ctor_get(v_canon_2763_, 1);
v_isSharedCheck_2794_ = !lean_is_exclusive(v_canon_2763_);
if (v_isSharedCheck_2794_ == 0)
{
v___x_2783_ = v_canon_2763_;
v_isShared_2784_ = v_isSharedCheck_2794_;
goto v_resetjp_2782_;
}
else
{
lean_inc(v_cacheInType_2781_);
lean_inc(v_cache_2780_);
lean_dec(v_canon_2763_);
v___x_2783_ = lean_box(0);
v_isShared_2784_ = v_isSharedCheck_2794_;
goto v_resetjp_2782_;
}
v_resetjp_2782_:
{
lean_object* v___x_2785_; lean_object* v___x_2787_; 
lean_inc(v___y_2760_);
v___x_2785_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2781_, v_e_2533_, v___y_2760_);
if (v_isShared_2784_ == 0)
{
lean_ctor_set(v___x_2783_, 1, v___x_2785_);
v___x_2787_ = v___x_2783_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v_cache_2780_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v___x_2785_);
v___x_2787_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
lean_object* v___x_2789_; 
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 11, v___x_2787_);
v___x_2789_ = v___x_2778_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2792_; 
v_reuseFailAlloc_2792_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2792_, 0, v_share_2764_);
lean_ctor_set(v_reuseFailAlloc_2792_, 1, v_maxFVar_2765_);
lean_ctor_set(v_reuseFailAlloc_2792_, 2, v_proofInstInfo_2766_);
lean_ctor_set(v_reuseFailAlloc_2792_, 3, v_proofInstInfoFVar_2767_);
lean_ctor_set(v_reuseFailAlloc_2792_, 4, v_letValue_2768_);
lean_ctor_set(v_reuseFailAlloc_2792_, 5, v_inferType_2769_);
lean_ctor_set(v_reuseFailAlloc_2792_, 6, v_getLevel_2770_);
lean_ctor_set(v_reuseFailAlloc_2792_, 7, v_congrInfo_2771_);
lean_ctor_set(v_reuseFailAlloc_2792_, 8, v_defEqI_2772_);
lean_ctor_set(v_reuseFailAlloc_2792_, 9, v_extensions_2773_);
lean_ctor_set(v_reuseFailAlloc_2792_, 10, v_issues_2774_);
lean_ctor_set(v_reuseFailAlloc_2792_, 11, v___x_2787_);
lean_ctor_set(v_reuseFailAlloc_2792_, 12, v_instanceOverrides_2775_);
lean_ctor_set_uint8(v_reuseFailAlloc_2792_, sizeof(void*)*13, v_debug_2776_);
v___x_2789_ = v_reuseFailAlloc_2792_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2790_; uint8_t v_tag_2791_; 
v___x_2790_ = lean_st_ref_put(v_a_2536_, v___x_2789_);
v_tag_2791_ = 0;
struct lean_results_1 _res = {v___y_2760_, v_tag_2791_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 4);
struct lean_results_1 _res = {v___y_2760_, v___y_2761_};
return _res;
}
}
}
}
case 5:
{
if (v_a_2534_ == 0)
{
lean_object* v___x_2796_; lean_object* v_canon_2797_; lean_object* v_cache_2798_; lean_object* v___x_2799_; 
v___x_2796_ = lean_st_ref_get(v_a_2536_);
v_canon_2797_ = lean_ctor_get(v___x_2796_, 11);
lean_inc_ref(v_canon_2797_);
lean_dec(v___x_2796_);
v_cache_2798_ = lean_ctor_get(v_canon_2797_, 0);
lean_inc_ref(v_cache_2798_);
lean_dec_ref(v_canon_2797_);
v___x_2799_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2798_, v_e_2533_);
lean_dec_ref(v_cache_2798_);
if (lean_obj_tag(v___x_2799_) == 1)
{
lean_object* v_val_2800_; uint8_t v_tag_2801_; 
lean_dec_ref_known(v_e_2533_, 2);
v_val_2800_ = lean_ctor_get(v___x_2799_, 0);
lean_inc(v_val_2800_);
lean_dec_ref_known(v___x_2799_, 1);
v_tag_2801_ = 0;
struct lean_results_1 _res = {v_val_2800_, v_tag_2801_};
return _res;
}
else
{
lean_object* v___y_2802_; uint8_t v___y_2803_; 
lean_dec(v___x_2799_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2802_ = _res.v0;
v___y_2803_ = _res.v1;
}
if (v___y_2803_ == 0)
{
lean_object* v___x_2804_; lean_object* v_canon_2805_; lean_object* v_share_2806_; lean_object* v_maxFVar_2807_; lean_object* v_proofInstInfo_2808_; lean_object* v_proofInstInfoFVar_2809_; lean_object* v_letValue_2810_; lean_object* v_inferType_2811_; lean_object* v_getLevel_2812_; lean_object* v_congrInfo_2813_; lean_object* v_defEqI_2814_; lean_object* v_extensions_2815_; lean_object* v_issues_2816_; lean_object* v_instanceOverrides_2817_; uint8_t v_debug_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2837_; 
v___x_2804_ = lean_st_ref_take(v_a_2536_);
v_canon_2805_ = lean_ctor_get(v___x_2804_, 11);
v_share_2806_ = lean_ctor_get(v___x_2804_, 0);
v_maxFVar_2807_ = lean_ctor_get(v___x_2804_, 1);
v_proofInstInfo_2808_ = lean_ctor_get(v___x_2804_, 2);
v_proofInstInfoFVar_2809_ = lean_ctor_get(v___x_2804_, 3);
v_letValue_2810_ = lean_ctor_get(v___x_2804_, 4);
v_inferType_2811_ = lean_ctor_get(v___x_2804_, 5);
v_getLevel_2812_ = lean_ctor_get(v___x_2804_, 6);
v_congrInfo_2813_ = lean_ctor_get(v___x_2804_, 7);
v_defEqI_2814_ = lean_ctor_get(v___x_2804_, 8);
v_extensions_2815_ = lean_ctor_get(v___x_2804_, 9);
v_issues_2816_ = lean_ctor_get(v___x_2804_, 10);
v_instanceOverrides_2817_ = lean_ctor_get(v___x_2804_, 12);
v_debug_2818_ = lean_ctor_get_uint8(v___x_2804_, sizeof(void*)*13);
v_isSharedCheck_2837_ = !lean_is_exclusive(v___x_2804_);
if (v_isSharedCheck_2837_ == 0)
{
v___x_2820_ = v___x_2804_;
v_isShared_2821_ = v_isSharedCheck_2837_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_instanceOverrides_2817_);
lean_inc(v_canon_2805_);
lean_inc(v_issues_2816_);
lean_inc(v_extensions_2815_);
lean_inc(v_defEqI_2814_);
lean_inc(v_congrInfo_2813_);
lean_inc(v_getLevel_2812_);
lean_inc(v_inferType_2811_);
lean_inc(v_letValue_2810_);
lean_inc(v_proofInstInfoFVar_2809_);
lean_inc(v_proofInstInfo_2808_);
lean_inc(v_maxFVar_2807_);
lean_inc(v_share_2806_);
lean_dec(v___x_2804_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2837_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v_cache_2822_; lean_object* v_cacheInType_2823_; lean_object* v___x_2825_; uint8_t v_isShared_2826_; uint8_t v_isSharedCheck_2836_; 
v_cache_2822_ = lean_ctor_get(v_canon_2805_, 0);
v_cacheInType_2823_ = lean_ctor_get(v_canon_2805_, 1);
v_isSharedCheck_2836_ = !lean_is_exclusive(v_canon_2805_);
if (v_isSharedCheck_2836_ == 0)
{
v___x_2825_ = v_canon_2805_;
v_isShared_2826_ = v_isSharedCheck_2836_;
goto v_resetjp_2824_;
}
else
{
lean_inc(v_cacheInType_2823_);
lean_inc(v_cache_2822_);
lean_dec(v_canon_2805_);
v___x_2825_ = lean_box(0);
v_isShared_2826_ = v_isSharedCheck_2836_;
goto v_resetjp_2824_;
}
v_resetjp_2824_:
{
lean_object* v___x_2827_; lean_object* v___x_2829_; 
lean_inc(v___y_2802_);
v___x_2827_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2822_, v_e_2533_, v___y_2802_);
if (v_isShared_2826_ == 0)
{
lean_ctor_set(v___x_2825_, 0, v___x_2827_);
v___x_2829_ = v___x_2825_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2835_; 
v_reuseFailAlloc_2835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2835_, 0, v___x_2827_);
lean_ctor_set(v_reuseFailAlloc_2835_, 1, v_cacheInType_2823_);
v___x_2829_ = v_reuseFailAlloc_2835_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
lean_object* v___x_2831_; 
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 11, v___x_2829_);
v___x_2831_ = v___x_2820_;
goto v_reusejp_2830_;
}
else
{
lean_object* v_reuseFailAlloc_2834_; 
v_reuseFailAlloc_2834_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2834_, 0, v_share_2806_);
lean_ctor_set(v_reuseFailAlloc_2834_, 1, v_maxFVar_2807_);
lean_ctor_set(v_reuseFailAlloc_2834_, 2, v_proofInstInfo_2808_);
lean_ctor_set(v_reuseFailAlloc_2834_, 3, v_proofInstInfoFVar_2809_);
lean_ctor_set(v_reuseFailAlloc_2834_, 4, v_letValue_2810_);
lean_ctor_set(v_reuseFailAlloc_2834_, 5, v_inferType_2811_);
lean_ctor_set(v_reuseFailAlloc_2834_, 6, v_getLevel_2812_);
lean_ctor_set(v_reuseFailAlloc_2834_, 7, v_congrInfo_2813_);
lean_ctor_set(v_reuseFailAlloc_2834_, 8, v_defEqI_2814_);
lean_ctor_set(v_reuseFailAlloc_2834_, 9, v_extensions_2815_);
lean_ctor_set(v_reuseFailAlloc_2834_, 10, v_issues_2816_);
lean_ctor_set(v_reuseFailAlloc_2834_, 11, v___x_2829_);
lean_ctor_set(v_reuseFailAlloc_2834_, 12, v_instanceOverrides_2817_);
lean_ctor_set_uint8(v_reuseFailAlloc_2834_, sizeof(void*)*13, v_debug_2818_);
v___x_2831_ = v_reuseFailAlloc_2834_;
goto v_reusejp_2830_;
}
v_reusejp_2830_:
{
lean_object* v___x_2832_; uint8_t v_tag_2833_; 
v___x_2832_ = lean_st_ref_put(v_a_2536_, v___x_2831_);
v_tag_2833_ = 0;
struct lean_results_1 _res = {v___y_2802_, v_tag_2833_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 2);
struct lean_results_1 _res = {v___y_2802_, v___y_2803_};
return _res;
}
}
}
else
{
lean_object* v___x_2838_; lean_object* v_canon_2839_; lean_object* v_cacheInType_2840_; lean_object* v___x_2841_; 
v___x_2838_ = lean_st_ref_get(v_a_2536_);
v_canon_2839_ = lean_ctor_get(v___x_2838_, 11);
lean_inc_ref(v_canon_2839_);
lean_dec(v___x_2838_);
v_cacheInType_2840_ = lean_ctor_get(v_canon_2839_, 1);
lean_inc_ref(v_cacheInType_2840_);
lean_dec_ref(v_canon_2839_);
v___x_2841_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2840_, v_e_2533_);
lean_dec_ref(v_cacheInType_2840_);
if (lean_obj_tag(v___x_2841_) == 1)
{
lean_object* v_val_2842_; uint8_t v_tag_2843_; 
lean_dec_ref_known(v_e_2533_, 2);
v_val_2842_ = lean_ctor_get(v___x_2841_, 0);
lean_inc(v_val_2842_);
lean_dec_ref_known(v___x_2841_, 1);
v_tag_2843_ = 0;
struct lean_results_1 _res = {v_val_2842_, v_tag_2843_};
return _res;
}
else
{
lean_object* v___y_2844_; uint8_t v___y_2845_; 
lean_dec(v___x_2841_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2844_ = _res.v0;
v___y_2845_ = _res.v1;
}
if (v___y_2845_ == 0)
{
lean_object* v___x_2846_; lean_object* v_canon_2847_; lean_object* v_share_2848_; lean_object* v_maxFVar_2849_; lean_object* v_proofInstInfo_2850_; lean_object* v_proofInstInfoFVar_2851_; lean_object* v_letValue_2852_; lean_object* v_inferType_2853_; lean_object* v_getLevel_2854_; lean_object* v_congrInfo_2855_; lean_object* v_defEqI_2856_; lean_object* v_extensions_2857_; lean_object* v_issues_2858_; lean_object* v_instanceOverrides_2859_; uint8_t v_debug_2860_; lean_object* v___x_2862_; uint8_t v_isShared_2863_; uint8_t v_isSharedCheck_2879_; 
v___x_2846_ = lean_st_ref_take(v_a_2536_);
v_canon_2847_ = lean_ctor_get(v___x_2846_, 11);
v_share_2848_ = lean_ctor_get(v___x_2846_, 0);
v_maxFVar_2849_ = lean_ctor_get(v___x_2846_, 1);
v_proofInstInfo_2850_ = lean_ctor_get(v___x_2846_, 2);
v_proofInstInfoFVar_2851_ = lean_ctor_get(v___x_2846_, 3);
v_letValue_2852_ = lean_ctor_get(v___x_2846_, 4);
v_inferType_2853_ = lean_ctor_get(v___x_2846_, 5);
v_getLevel_2854_ = lean_ctor_get(v___x_2846_, 6);
v_congrInfo_2855_ = lean_ctor_get(v___x_2846_, 7);
v_defEqI_2856_ = lean_ctor_get(v___x_2846_, 8);
v_extensions_2857_ = lean_ctor_get(v___x_2846_, 9);
v_issues_2858_ = lean_ctor_get(v___x_2846_, 10);
v_instanceOverrides_2859_ = lean_ctor_get(v___x_2846_, 12);
v_debug_2860_ = lean_ctor_get_uint8(v___x_2846_, sizeof(void*)*13);
v_isSharedCheck_2879_ = !lean_is_exclusive(v___x_2846_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2862_ = v___x_2846_;
v_isShared_2863_ = v_isSharedCheck_2879_;
goto v_resetjp_2861_;
}
else
{
lean_inc(v_instanceOverrides_2859_);
lean_inc(v_canon_2847_);
lean_inc(v_issues_2858_);
lean_inc(v_extensions_2857_);
lean_inc(v_defEqI_2856_);
lean_inc(v_congrInfo_2855_);
lean_inc(v_getLevel_2854_);
lean_inc(v_inferType_2853_);
lean_inc(v_letValue_2852_);
lean_inc(v_proofInstInfoFVar_2851_);
lean_inc(v_proofInstInfo_2850_);
lean_inc(v_maxFVar_2849_);
lean_inc(v_share_2848_);
lean_dec(v___x_2846_);
v___x_2862_ = lean_box(0);
v_isShared_2863_ = v_isSharedCheck_2879_;
goto v_resetjp_2861_;
}
v_resetjp_2861_:
{
lean_object* v_cache_2864_; lean_object* v_cacheInType_2865_; lean_object* v___x_2867_; uint8_t v_isShared_2868_; uint8_t v_isSharedCheck_2878_; 
v_cache_2864_ = lean_ctor_get(v_canon_2847_, 0);
v_cacheInType_2865_ = lean_ctor_get(v_canon_2847_, 1);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_canon_2847_);
if (v_isSharedCheck_2878_ == 0)
{
v___x_2867_ = v_canon_2847_;
v_isShared_2868_ = v_isSharedCheck_2878_;
goto v_resetjp_2866_;
}
else
{
lean_inc(v_cacheInType_2865_);
lean_inc(v_cache_2864_);
lean_dec(v_canon_2847_);
v___x_2867_ = lean_box(0);
v_isShared_2868_ = v_isSharedCheck_2878_;
goto v_resetjp_2866_;
}
v_resetjp_2866_:
{
lean_object* v___x_2869_; lean_object* v___x_2871_; 
lean_inc(v___y_2844_);
v___x_2869_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2865_, v_e_2533_, v___y_2844_);
if (v_isShared_2868_ == 0)
{
lean_ctor_set(v___x_2867_, 1, v___x_2869_);
v___x_2871_ = v___x_2867_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2877_; 
v_reuseFailAlloc_2877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2877_, 0, v_cache_2864_);
lean_ctor_set(v_reuseFailAlloc_2877_, 1, v___x_2869_);
v___x_2871_ = v_reuseFailAlloc_2877_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
lean_object* v___x_2873_; 
if (v_isShared_2863_ == 0)
{
lean_ctor_set(v___x_2862_, 11, v___x_2871_);
v___x_2873_ = v___x_2862_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v_share_2848_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v_maxFVar_2849_);
lean_ctor_set(v_reuseFailAlloc_2876_, 2, v_proofInstInfo_2850_);
lean_ctor_set(v_reuseFailAlloc_2876_, 3, v_proofInstInfoFVar_2851_);
lean_ctor_set(v_reuseFailAlloc_2876_, 4, v_letValue_2852_);
lean_ctor_set(v_reuseFailAlloc_2876_, 5, v_inferType_2853_);
lean_ctor_set(v_reuseFailAlloc_2876_, 6, v_getLevel_2854_);
lean_ctor_set(v_reuseFailAlloc_2876_, 7, v_congrInfo_2855_);
lean_ctor_set(v_reuseFailAlloc_2876_, 8, v_defEqI_2856_);
lean_ctor_set(v_reuseFailAlloc_2876_, 9, v_extensions_2857_);
lean_ctor_set(v_reuseFailAlloc_2876_, 10, v_issues_2858_);
lean_ctor_set(v_reuseFailAlloc_2876_, 11, v___x_2871_);
lean_ctor_set(v_reuseFailAlloc_2876_, 12, v_instanceOverrides_2859_);
lean_ctor_set_uint8(v_reuseFailAlloc_2876_, sizeof(void*)*13, v_debug_2860_);
v___x_2873_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
lean_object* v___x_2874_; uint8_t v_tag_2875_; 
v___x_2874_ = lean_st_ref_put(v_a_2536_, v___x_2873_);
v_tag_2875_ = 0;
struct lean_results_1 _res = {v___y_2844_, v_tag_2875_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 2);
struct lean_results_1 _res = {v___y_2844_, v___y_2845_};
return _res;
}
}
}
}
case 11:
{
if (v_a_2534_ == 0)
{
lean_object* v___x_2880_; lean_object* v_canon_2881_; lean_object* v_cache_2882_; lean_object* v___x_2883_; 
v___x_2880_ = lean_st_ref_get(v_a_2536_);
v_canon_2881_ = lean_ctor_get(v___x_2880_, 11);
lean_inc_ref(v_canon_2881_);
lean_dec(v___x_2880_);
v_cache_2882_ = lean_ctor_get(v_canon_2881_, 0);
lean_inc_ref(v_cache_2882_);
lean_dec_ref(v_canon_2881_);
v___x_2883_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2882_, v_e_2533_);
lean_dec_ref(v_cache_2882_);
if (lean_obj_tag(v___x_2883_) == 1)
{
lean_object* v_val_2884_; uint8_t v_tag_2885_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2884_ = lean_ctor_get(v___x_2883_, 0);
lean_inc(v_val_2884_);
lean_dec_ref_known(v___x_2883_, 1);
v_tag_2885_ = 0;
struct lean_results_1 _res = {v_val_2884_, v_tag_2885_};
return _res;
}
else
{
lean_object* v___y_2886_; uint8_t v___y_2887_; 
lean_dec(v___x_2883_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2886_ = _res.v0;
v___y_2887_ = _res.v1;
}
if (v___y_2887_ == 0)
{
lean_object* v___x_2888_; lean_object* v_canon_2889_; lean_object* v_share_2890_; lean_object* v_maxFVar_2891_; lean_object* v_proofInstInfo_2892_; lean_object* v_proofInstInfoFVar_2893_; lean_object* v_letValue_2894_; lean_object* v_inferType_2895_; lean_object* v_getLevel_2896_; lean_object* v_congrInfo_2897_; lean_object* v_defEqI_2898_; lean_object* v_extensions_2899_; lean_object* v_issues_2900_; lean_object* v_instanceOverrides_2901_; uint8_t v_debug_2902_; lean_object* v___x_2904_; uint8_t v_isShared_2905_; uint8_t v_isSharedCheck_2921_; 
v___x_2888_ = lean_st_ref_take(v_a_2536_);
v_canon_2889_ = lean_ctor_get(v___x_2888_, 11);
v_share_2890_ = lean_ctor_get(v___x_2888_, 0);
v_maxFVar_2891_ = lean_ctor_get(v___x_2888_, 1);
v_proofInstInfo_2892_ = lean_ctor_get(v___x_2888_, 2);
v_proofInstInfoFVar_2893_ = lean_ctor_get(v___x_2888_, 3);
v_letValue_2894_ = lean_ctor_get(v___x_2888_, 4);
v_inferType_2895_ = lean_ctor_get(v___x_2888_, 5);
v_getLevel_2896_ = lean_ctor_get(v___x_2888_, 6);
v_congrInfo_2897_ = lean_ctor_get(v___x_2888_, 7);
v_defEqI_2898_ = lean_ctor_get(v___x_2888_, 8);
v_extensions_2899_ = lean_ctor_get(v___x_2888_, 9);
v_issues_2900_ = lean_ctor_get(v___x_2888_, 10);
v_instanceOverrides_2901_ = lean_ctor_get(v___x_2888_, 12);
v_debug_2902_ = lean_ctor_get_uint8(v___x_2888_, sizeof(void*)*13);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2888_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2904_ = v___x_2888_;
v_isShared_2905_ = v_isSharedCheck_2921_;
goto v_resetjp_2903_;
}
else
{
lean_inc(v_instanceOverrides_2901_);
lean_inc(v_canon_2889_);
lean_inc(v_issues_2900_);
lean_inc(v_extensions_2899_);
lean_inc(v_defEqI_2898_);
lean_inc(v_congrInfo_2897_);
lean_inc(v_getLevel_2896_);
lean_inc(v_inferType_2895_);
lean_inc(v_letValue_2894_);
lean_inc(v_proofInstInfoFVar_2893_);
lean_inc(v_proofInstInfo_2892_);
lean_inc(v_maxFVar_2891_);
lean_inc(v_share_2890_);
lean_dec(v___x_2888_);
v___x_2904_ = lean_box(0);
v_isShared_2905_ = v_isSharedCheck_2921_;
goto v_resetjp_2903_;
}
v_resetjp_2903_:
{
lean_object* v_cache_2906_; lean_object* v_cacheInType_2907_; lean_object* v___x_2909_; uint8_t v_isShared_2910_; uint8_t v_isSharedCheck_2920_; 
v_cache_2906_ = lean_ctor_get(v_canon_2889_, 0);
v_cacheInType_2907_ = lean_ctor_get(v_canon_2889_, 1);
v_isSharedCheck_2920_ = !lean_is_exclusive(v_canon_2889_);
if (v_isSharedCheck_2920_ == 0)
{
v___x_2909_ = v_canon_2889_;
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
else
{
lean_inc(v_cacheInType_2907_);
lean_inc(v_cache_2906_);
lean_dec(v_canon_2889_);
v___x_2909_ = lean_box(0);
v_isShared_2910_ = v_isSharedCheck_2920_;
goto v_resetjp_2908_;
}
v_resetjp_2908_:
{
lean_object* v___x_2911_; lean_object* v___x_2913_; 
lean_inc(v___y_2886_);
v___x_2911_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2906_, v_e_2533_, v___y_2886_);
if (v_isShared_2910_ == 0)
{
lean_ctor_set(v___x_2909_, 0, v___x_2911_);
v___x_2913_ = v___x_2909_;
goto v_reusejp_2912_;
}
else
{
lean_object* v_reuseFailAlloc_2919_; 
v_reuseFailAlloc_2919_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2919_, 0, v___x_2911_);
lean_ctor_set(v_reuseFailAlloc_2919_, 1, v_cacheInType_2907_);
v___x_2913_ = v_reuseFailAlloc_2919_;
goto v_reusejp_2912_;
}
v_reusejp_2912_:
{
lean_object* v___x_2915_; 
if (v_isShared_2905_ == 0)
{
lean_ctor_set(v___x_2904_, 11, v___x_2913_);
v___x_2915_ = v___x_2904_;
goto v_reusejp_2914_;
}
else
{
lean_object* v_reuseFailAlloc_2918_; 
v_reuseFailAlloc_2918_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2918_, 0, v_share_2890_);
lean_ctor_set(v_reuseFailAlloc_2918_, 1, v_maxFVar_2891_);
lean_ctor_set(v_reuseFailAlloc_2918_, 2, v_proofInstInfo_2892_);
lean_ctor_set(v_reuseFailAlloc_2918_, 3, v_proofInstInfoFVar_2893_);
lean_ctor_set(v_reuseFailAlloc_2918_, 4, v_letValue_2894_);
lean_ctor_set(v_reuseFailAlloc_2918_, 5, v_inferType_2895_);
lean_ctor_set(v_reuseFailAlloc_2918_, 6, v_getLevel_2896_);
lean_ctor_set(v_reuseFailAlloc_2918_, 7, v_congrInfo_2897_);
lean_ctor_set(v_reuseFailAlloc_2918_, 8, v_defEqI_2898_);
lean_ctor_set(v_reuseFailAlloc_2918_, 9, v_extensions_2899_);
lean_ctor_set(v_reuseFailAlloc_2918_, 10, v_issues_2900_);
lean_ctor_set(v_reuseFailAlloc_2918_, 11, v___x_2913_);
lean_ctor_set(v_reuseFailAlloc_2918_, 12, v_instanceOverrides_2901_);
lean_ctor_set_uint8(v_reuseFailAlloc_2918_, sizeof(void*)*13, v_debug_2902_);
v___x_2915_ = v_reuseFailAlloc_2918_;
goto v_reusejp_2914_;
}
v_reusejp_2914_:
{
lean_object* v___x_2916_; uint8_t v_tag_2917_; 
v___x_2916_ = lean_st_ref_put(v_a_2536_, v___x_2915_);
v_tag_2917_ = 0;
struct lean_results_1 _res = {v___y_2886_, v_tag_2917_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2886_, v___y_2887_};
return _res;
}
}
}
else
{
lean_object* v___x_2922_; lean_object* v_canon_2923_; lean_object* v_cacheInType_2924_; lean_object* v___x_2925_; 
v___x_2922_ = lean_st_ref_get(v_a_2536_);
v_canon_2923_ = lean_ctor_get(v___x_2922_, 11);
lean_inc_ref(v_canon_2923_);
lean_dec(v___x_2922_);
v_cacheInType_2924_ = lean_ctor_get(v_canon_2923_, 1);
lean_inc_ref(v_cacheInType_2924_);
lean_dec_ref(v_canon_2923_);
v___x_2925_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2924_, v_e_2533_);
lean_dec_ref(v_cacheInType_2924_);
if (lean_obj_tag(v___x_2925_) == 1)
{
lean_object* v_val_2926_; uint8_t v_tag_2927_; 
lean_dec_ref_known(v_e_2533_, 3);
v_val_2926_ = lean_ctor_get(v___x_2925_, 0);
lean_inc(v_val_2926_);
lean_dec_ref_known(v___x_2925_, 1);
v_tag_2927_ = 0;
struct lean_results_1 _res = {v_val_2926_, v_tag_2927_};
return _res;
}
else
{
lean_object* v___y_2928_; uint8_t v___y_2929_; 
lean_dec(v___x_2925_);
lean_inc_ref(v_e_2533_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_2533_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2928_ = _res.v0;
v___y_2929_ = _res.v1;
}
if (v___y_2929_ == 0)
{
lean_object* v___x_2930_; lean_object* v_canon_2931_; lean_object* v_share_2932_; lean_object* v_maxFVar_2933_; lean_object* v_proofInstInfo_2934_; lean_object* v_proofInstInfoFVar_2935_; lean_object* v_letValue_2936_; lean_object* v_inferType_2937_; lean_object* v_getLevel_2938_; lean_object* v_congrInfo_2939_; lean_object* v_defEqI_2940_; lean_object* v_extensions_2941_; lean_object* v_issues_2942_; lean_object* v_instanceOverrides_2943_; uint8_t v_debug_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2963_; 
v___x_2930_ = lean_st_ref_take(v_a_2536_);
v_canon_2931_ = lean_ctor_get(v___x_2930_, 11);
v_share_2932_ = lean_ctor_get(v___x_2930_, 0);
v_maxFVar_2933_ = lean_ctor_get(v___x_2930_, 1);
v_proofInstInfo_2934_ = lean_ctor_get(v___x_2930_, 2);
v_proofInstInfoFVar_2935_ = lean_ctor_get(v___x_2930_, 3);
v_letValue_2936_ = lean_ctor_get(v___x_2930_, 4);
v_inferType_2937_ = lean_ctor_get(v___x_2930_, 5);
v_getLevel_2938_ = lean_ctor_get(v___x_2930_, 6);
v_congrInfo_2939_ = lean_ctor_get(v___x_2930_, 7);
v_defEqI_2940_ = lean_ctor_get(v___x_2930_, 8);
v_extensions_2941_ = lean_ctor_get(v___x_2930_, 9);
v_issues_2942_ = lean_ctor_get(v___x_2930_, 10);
v_instanceOverrides_2943_ = lean_ctor_get(v___x_2930_, 12);
v_debug_2944_ = lean_ctor_get_uint8(v___x_2930_, sizeof(void*)*13);
v_isSharedCheck_2963_ = !lean_is_exclusive(v___x_2930_);
if (v_isSharedCheck_2963_ == 0)
{
v___x_2946_ = v___x_2930_;
v_isShared_2947_ = v_isSharedCheck_2963_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_instanceOverrides_2943_);
lean_inc(v_canon_2931_);
lean_inc(v_issues_2942_);
lean_inc(v_extensions_2941_);
lean_inc(v_defEqI_2940_);
lean_inc(v_congrInfo_2939_);
lean_inc(v_getLevel_2938_);
lean_inc(v_inferType_2937_);
lean_inc(v_letValue_2936_);
lean_inc(v_proofInstInfoFVar_2935_);
lean_inc(v_proofInstInfo_2934_);
lean_inc(v_maxFVar_2933_);
lean_inc(v_share_2932_);
lean_dec(v___x_2930_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2963_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v_cache_2948_; lean_object* v_cacheInType_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2962_; 
v_cache_2948_ = lean_ctor_get(v_canon_2931_, 0);
v_cacheInType_2949_ = lean_ctor_get(v_canon_2931_, 1);
v_isSharedCheck_2962_ = !lean_is_exclusive(v_canon_2931_);
if (v_isSharedCheck_2962_ == 0)
{
v___x_2951_ = v_canon_2931_;
v_isShared_2952_ = v_isSharedCheck_2962_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_cacheInType_2949_);
lean_inc(v_cache_2948_);
lean_dec(v_canon_2931_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2962_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2953_; lean_object* v___x_2955_; 
lean_inc(v___y_2928_);
v___x_2953_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2949_, v_e_2533_, v___y_2928_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 1, v___x_2953_);
v___x_2955_ = v___x_2951_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2961_; 
v_reuseFailAlloc_2961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2961_, 0, v_cache_2948_);
lean_ctor_set(v_reuseFailAlloc_2961_, 1, v___x_2953_);
v___x_2955_ = v_reuseFailAlloc_2961_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
lean_object* v___x_2957_; 
if (v_isShared_2947_ == 0)
{
lean_ctor_set(v___x_2946_, 11, v___x_2955_);
v___x_2957_ = v___x_2946_;
goto v_reusejp_2956_;
}
else
{
lean_object* v_reuseFailAlloc_2960_; 
v_reuseFailAlloc_2960_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2960_, 0, v_share_2932_);
lean_ctor_set(v_reuseFailAlloc_2960_, 1, v_maxFVar_2933_);
lean_ctor_set(v_reuseFailAlloc_2960_, 2, v_proofInstInfo_2934_);
lean_ctor_set(v_reuseFailAlloc_2960_, 3, v_proofInstInfoFVar_2935_);
lean_ctor_set(v_reuseFailAlloc_2960_, 4, v_letValue_2936_);
lean_ctor_set(v_reuseFailAlloc_2960_, 5, v_inferType_2937_);
lean_ctor_set(v_reuseFailAlloc_2960_, 6, v_getLevel_2938_);
lean_ctor_set(v_reuseFailAlloc_2960_, 7, v_congrInfo_2939_);
lean_ctor_set(v_reuseFailAlloc_2960_, 8, v_defEqI_2940_);
lean_ctor_set(v_reuseFailAlloc_2960_, 9, v_extensions_2941_);
lean_ctor_set(v_reuseFailAlloc_2960_, 10, v_issues_2942_);
lean_ctor_set(v_reuseFailAlloc_2960_, 11, v___x_2955_);
lean_ctor_set(v_reuseFailAlloc_2960_, 12, v_instanceOverrides_2943_);
lean_ctor_set_uint8(v_reuseFailAlloc_2960_, sizeof(void*)*13, v_debug_2944_);
v___x_2957_ = v_reuseFailAlloc_2960_;
goto v_reusejp_2956_;
}
v_reusejp_2956_:
{
lean_object* v___x_2958_; uint8_t v_tag_2959_; 
v___x_2958_ = lean_st_ref_put(v_a_2536_, v___x_2957_);
v_tag_2959_ = 0;
struct lean_results_1 _res = {v___y_2928_, v_tag_2959_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_2533_, 3);
struct lean_results_1 _res = {v___y_2928_, v___y_2929_};
return _res;
}
}
}
}
case 10:
{
lean_object* v_data_2964_; lean_object* v_expr_2965_; lean_object* v___y_2966_; uint8_t v___y_2967_; 
v_data_2964_ = lean_ctor_get(v_e_2533_, 0);
v_expr_2965_ = lean_ctor_get(v_e_2533_, 1);
lean_inc_ref(v_expr_2965_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_expr_2965_, v_a_2534_, v_a_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_, v_a_2540_);
v___y_2966_ = _res.v0;
v___y_2967_ = _res.v1;
}
if (v___y_2967_ == 0)
{
size_t v___x_2968_; size_t v___x_2969_; uint8_t v___x_2970_; 
v___x_2968_ = lean_ptr_addr(v_expr_2965_);
v___x_2969_ = lean_ptr_addr(v___y_2966_);
v___x_2970_ = lean_usize_dec_eq(v___x_2968_, v___x_2969_);
if (v___x_2970_ == 0)
{
lean_object* v___x_2971_; uint8_t v_tag_2972_; 
lean_inc(v_data_2964_);
lean_dec_ref_known(v_e_2533_, 2);
v___x_2971_ = l_Lean_Expr_mdata___override(v_data_2964_, v___y_2966_);
v_tag_2972_ = 0;
struct lean_results_1 _res = {v___x_2971_, v_tag_2972_};
return _res;
}
else
{
uint8_t v_tag_2973_; 
lean_dec(v___y_2966_);
v_tag_2973_ = 0;
struct lean_results_1 _res = {v_e_2533_, v_tag_2973_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_2533_, 2);
struct lean_results_1 _res = {v___y_2966_, v___y_2967_};
return _res;
}
}
default: 
{
uint8_t v_tag_2974_; 
v_tag_2974_ = 0;
struct lean_results_1 _res = {v_e_2533_, v_tag_2974_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(lean_object* v_e_2975_, uint8_t v_a_2976_, lean_object* v_a_2977_, lean_object* v_a_2978_, lean_object* v_a_2979_, lean_object* v_a_2980_, lean_object* v_a_2981_, lean_object* v_a_2982_){
_start:
{
if (v_a_2976_ == 0)
{
uint8_t v___x_2984_; lean_object* v___y_2985_; uint8_t v___y_2986_; 
v___x_2984_ = 1;
lean_inc_ref(v_e_2975_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_e_2975_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_);
v___y_2985_ = _res.v0;
v___y_2986_ = _res.v1;
}
if (v___y_2986_ == 0)
{
uint8_t v___x_2987_; 
v___x_2987_ = lean_unbox(v___y_2985_);
lean_dec(v___y_2985_);
if (v___x_2987_ == 0)
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_2975_, v___x_2984_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_);
}
else
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_2975_, v_a_2976_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_);
}
}
else
{
uint8_t v_tag_2992_; 
lean_dec_ref(v_e_2975_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2985_, v_tag_2992_};
return _res;
}
}
else
{
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_2975_, v_a_2976_, v_a_2977_, v_a_2978_, v_a_2979_, v_a_2980_, v_a_2981_, v_a_2982_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(lean_object* v_fvars_2995_, lean_object* v_e_2996_, uint8_t v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_){
_start:
{
if (lean_ptr_tag(v_e_2996_) == 7)
{
lean_object* v_binderName_3005_; lean_object* v_binderType_3006_; lean_object* v_body_3007_; uint8_t v_binderInfo_3008_; lean_object* v___f_3009_; lean_object* v___x_3010_; lean_object* v___y_3011_; uint8_t v___y_3012_; 
v_binderName_3005_ = lean_ctor_get(v_e_2996_, 0);
lean_inc(v_binderName_3005_);
v_binderType_3006_ = lean_ctor_get(v_e_2996_, 1);
lean_inc_ref(v_binderType_3006_);
v_body_3007_ = lean_ctor_get(v_e_2996_, 2);
lean_inc_ref(v_body_3007_);
v_binderInfo_3008_ = lean_ctor_get_uint8(v_e_2996_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2996_, 3);
lean_inc_ref(v_fvars_2995_);
v___f_3009_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed), 11, 2);
lean_closure_set(v___f_3009_, 0, v_fvars_2995_);
lean_closure_set(v___f_3009_, 1, v_body_3007_);
v___x_3010_ = lean_expr_instantiate_rev(v_binderType_3006_, v_fvars_2995_);
lean_dec_ref(v_fvars_2995_);
lean_dec_ref(v_binderType_3006_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3010_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
uint8_t v___x_3013_; 
v___x_3013_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(v_binderName_3005_, v_binderInfo_3008_, v___y_3011_, v___f_3009_, v___x_3013_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
}
else
{
lean_dec_ref(v___f_3009_);
lean_dec(v_binderName_3005_);
struct lean_results_1 _res = {v___y_3011_, v___y_3012_};
return _res;
}
}
else
{
lean_object* v___x_3016_; lean_object* v___y_3017_; uint8_t v___y_3018_; 
v___x_3016_ = lean_expr_instantiate_rev(v_e_2996_, v_fvars_2995_);
lean_dec_ref(v_e_2996_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3016_, v_a_2997_, v_a_2998_, v_a_2999_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
v___y_3017_ = _res.v0;
v___y_3018_ = _res.v1;
}
if (v___y_3018_ == 0)
{
uint8_t v___x_3019_; uint8_t v___x_3020_; uint8_t v___x_3021_; lean_object* v___y_3022_; uint8_t v___y_3023_; 
v___x_3019_ = 0;
v___x_3020_ = 1;
v___x_3021_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_2995_, v___y_3017_, v___x_3019_, v___x_3020_, v___x_3020_, v___x_3021_, v_a_3000_, v_a_3001_, v_a_3002_, v_a_3003_);
v___y_3022_ = _res.v0;
v___y_3023_ = _res.v1;
}
lean_dec_ref(v_fvars_2995_);
struct lean_results_1 _res = {v___y_3022_, v___y_3023_};
return _res;
}
else
{
lean_dec_ref(v_fvars_2995_);
struct lean_results_1 _res = {v___y_3017_, v___y_3018_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(lean_object* v_fvars_3024_, lean_object* v_body_3025_, lean_object* v_x_3026_, uint8_t v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_){
_start:
{
lean_object* v___x_3035_; 
v___x_3035_ = lean_array_push(v_fvars_3024_, v_x_3026_);
return l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_3035_, v_body_3025_, v___y_3027_, v___y_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost___boxed(lean_object* v_e_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_, lean_object* v_a_3042_, lean_object* v_a_3043_, lean_object* v_a_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_){
_start:
{
uint8_t v_a_boxed_3047_; lean_object* v_res_3048_; 
v_a_boxed_3047_ = lean_unbox(v_a_3039_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_3038_, v_a_boxed_3047_, v_a_3040_, v_a_3041_, v_a_3042_, v_a_3043_, v_a_3044_, v_a_3045_);
v_res_3048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3048_, 0, _res.v0);
}
lean_dec(v_a_3045_);
lean_dec_ref(v_a_3044_);
lean_dec(v_a_3043_);
lean_dec_ref(v_a_3042_);
lean_dec(v_a_3041_);
lean_dec_ref(v_a_3040_);
return v_res_3048_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27___boxed(lean_object* v_e_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_){
_start:
{
uint8_t v_a_boxed_3058_; lean_object* v_res_3059_; 
v_a_boxed_3058_ = lean_unbox(v_a_3050_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v_e_3049_, v_a_boxed_3058_, v_a_3051_, v_a_3052_, v_a_3053_, v_a_3054_, v_a_3055_, v_a_3056_);
v_res_3059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3059_, 0, _res.v0);
}
lean_dec(v_a_3056_);
lean_dec_ref(v_a_3055_);
lean_dec(v_a_3054_);
lean_dec_ref(v_a_3053_);
lean_dec(v_a_3052_);
lean_dec_ref(v_a_3051_);
return v_res_3059_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___boxed(lean_object* v_ofNat_3060_, lean_object* v_00_u03b1_3061_, lean_object* v_n_3062_, lean_object* v_inst_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_){
_start:
{
uint8_t v_a_boxed_3072_; lean_object* v_res_3073_; 
v_a_boxed_3072_ = lean_unbox(v_a_3064_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(v_ofNat_3060_, v_00_u03b1_3061_, v_n_3062_, v_inst_3063_, v_a_boxed_3072_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_, v_a_3070_);
v_res_3073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3073_, 0, _res.v0);
}
lean_dec(v_a_3070_);
lean_dec_ref(v_a_3069_);
lean_dec(v_a_3068_);
lean_dec_ref(v_a_3067_);
lean_dec(v_a_3066_);
lean_dec_ref(v_a_3065_);
lean_dec_ref(v_ofNat_3060_);
return v_res_3073_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___boxed(lean_object* v_e_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_){
_start:
{
uint8_t v_a_boxed_3083_; lean_object* v_res_3084_; 
v_a_boxed_3083_ = lean_unbox(v_a_3075_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_3074_, v_a_boxed_3083_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_);
v_res_3084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3084_, 0, _res.v0);
}
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
return v_res_3084_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType___boxed(lean_object* v_e_3085_, lean_object* v_a_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_){
_start:
{
uint8_t v_a_boxed_3094_; lean_object* v_res_3095_; 
v_a_boxed_3094_ = lean_unbox(v_a_3086_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_e_3085_, v_a_boxed_3094_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_, v_a_3092_);
v_res_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3095_, 0, _res.v0);
}
lean_dec(v_a_3092_);
lean_dec_ref(v_a_3091_);
lean_dec(v_a_3090_);
lean_dec_ref(v_a_3089_);
lean_dec(v_a_3088_);
lean_dec_ref(v_a_3087_);
return v_res_3095_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___boxed(lean_object* v_fvars_3096_, lean_object* v_e_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_){
_start:
{
uint8_t v_a_boxed_3106_; lean_object* v_res_3107_; 
v_a_boxed_3106_ = lean_unbox(v_a_3098_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v_fvars_3096_, v_e_3097_, v_a_boxed_3106_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_);
v_res_3107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3107_, 0, _res.v0);
}
lean_dec(v_a_3104_);
lean_dec_ref(v_a_3103_);
lean_dec(v_a_3102_);
lean_dec_ref(v_a_3101_);
lean_dec(v_a_3100_);
lean_dec_ref(v_a_3099_);
return v_res_3107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___boxed(lean_object* v_fvars_3108_, lean_object* v_e_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_, lean_object* v_a_3112_, lean_object* v_a_3113_, lean_object* v_a_3114_, lean_object* v_a_3115_, lean_object* v_a_3116_, lean_object* v_a_3117_){
_start:
{
uint8_t v_a_boxed_3118_; lean_object* v_res_3119_; 
v_a_boxed_3118_ = lean_unbox(v_a_3110_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v_fvars_3108_, v_e_3109_, v_a_boxed_3118_, v_a_3111_, v_a_3112_, v_a_3113_, v_a_3114_, v_a_3115_, v_a_3116_);
v_res_3119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3119_, 0, _res.v0);
}
lean_dec(v_a_3116_);
lean_dec_ref(v_a_3115_);
lean_dec(v_a_3114_);
lean_dec_ref(v_a_3113_);
lean_dec(v_a_3112_);
lean_dec_ref(v_a_3111_);
return v_res_3119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27___boxed(lean_object* v_e_3120_, lean_object* v_report_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_){
_start:
{
uint8_t v_report_boxed_3130_; uint8_t v_a_boxed_3131_; lean_object* v_res_3132_; 
v_report_boxed_3130_ = lean_unbox(v_report_3121_);
v_a_boxed_3131_ = lean_unbox(v_a_3122_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_3120_, v_report_boxed_3130_, v_a_boxed_3131_, v_a_3123_, v_a_3124_, v_a_3125_, v_a_3126_, v_a_3127_, v_a_3128_);
v_res_3132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3132_, 0, _res.v0);
}
lean_dec(v_a_3128_);
lean_dec_ref(v_a_3127_);
lean_dec(v_a_3126_);
lean_dec_ref(v_a_3125_);
lean_dec(v_a_3124_);
lean_dec_ref(v_a_3123_);
return v_res_3132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch___boxed(lean_object* v_e_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_, lean_object* v_a_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_){
_start:
{
uint8_t v_a_boxed_3142_; lean_object* v_res_3143_; 
v_a_boxed_3142_ = lean_unbox(v_a_3134_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(v_e_3133_, v_a_boxed_3142_, v_a_3135_, v_a_3136_, v_a_3137_, v_a_3138_, v_a_3139_, v_a_3140_);
v_res_3143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3143_, 0, _res.v0);
}
lean_dec(v_a_3140_);
lean_dec_ref(v_a_3139_);
lean_dec(v_a_3138_);
lean_dec_ref(v_a_3137_);
lean_dec(v_a_3136_);
lean_dec_ref(v_a_3135_);
return v_res_3143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___boxed(lean_object* v_fvars_3144_, lean_object* v_e_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_, lean_object* v_a_3148_, lean_object* v_a_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_){
_start:
{
uint8_t v_a_boxed_3154_; lean_object* v_res_3155_; 
v_a_boxed_3154_ = lean_unbox(v_a_3146_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v_fvars_3144_, v_e_3145_, v_a_boxed_3154_, v_a_3147_, v_a_3148_, v_a_3149_, v_a_3150_, v_a_3151_, v_a_3152_);
v_res_3155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3155_, 0, _res.v0);
}
lean_dec(v_a_3152_);
lean_dec_ref(v_a_3151_);
lean_dec(v_a_3150_);
lean_dec_ref(v_a_3149_);
lean_dec(v_a_3148_);
lean_dec_ref(v_a_3147_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond___boxed(lean_object* v_f_3156_, lean_object* v_00_u03b1_3157_, lean_object* v_c_3158_, lean_object* v_a_3159_, lean_object* v_b_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_){
_start:
{
uint8_t v_a_boxed_3169_; lean_object* v_res_3170_; 
v_a_boxed_3169_ = lean_unbox(v_a_3161_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(v_f_3156_, v_00_u03b1_3157_, v_c_3158_, v_a_3159_, v_b_3160_, v_a_boxed_3169_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_);
v_res_3170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3170_, 0, _res.v0);
}
lean_dec(v_a_3167_);
lean_dec_ref(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec_ref(v_a_3164_);
lean_dec(v_a_3163_);
lean_dec_ref(v_a_3162_);
return v_res_3170_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte___boxed(lean_object* v_f_3171_, lean_object* v_00_u03b1_3172_, lean_object* v_c_3173_, lean_object* v_inst_3174_, lean_object* v_a_3175_, lean_object* v_b_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_){
_start:
{
uint8_t v_a_boxed_3185_; lean_object* v_res_3186_; 
v_a_boxed_3185_ = lean_unbox(v_a_3177_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(v_f_3171_, v_00_u03b1_3172_, v_c_3173_, v_inst_3174_, v_a_3175_, v_b_3176_, v_a_boxed_3185_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_);
v_res_3186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3186_, 0, _res.v0);
}
lean_dec(v_a_3183_);
lean_dec_ref(v_a_3182_);
lean_dec(v_a_3181_);
lean_dec_ref(v_a_3180_);
lean_dec(v_a_3179_);
lean_dec_ref(v_a_3178_);
return v_res_3186_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___boxed(lean_object* v_e_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_){
_start:
{
uint8_t v_a_boxed_3196_; lean_object* v_res_3197_; 
v_a_boxed_3196_ = lean_unbox(v_a_3188_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(v_e_3187_, v_a_boxed_3196_, v_a_3189_, v_a_3190_, v_a_3191_, v_a_3192_, v_a_3193_, v_a_3194_);
v_res_3197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3197_, 0, _res.v0);
}
lean_dec(v_a_3194_);
lean_dec_ref(v_a_3193_);
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_a_3190_);
lean_dec_ref(v_a_3189_);
return v_res_3197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___boxed(lean_object* v_e_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_){
_start:
{
uint8_t v_a_boxed_3207_; lean_object* v_res_3208_; 
v_a_boxed_3207_ = lean_unbox(v_a_3199_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_3198_, v_a_boxed_3207_, v_a_3200_, v_a_3201_, v_a_3202_, v_a_3203_, v_a_3204_, v_a_3205_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v_a_3205_);
lean_dec_ref(v_a_3204_);
lean_dec(v_a_3203_);
lean_dec_ref(v_a_3202_);
lean_dec(v_a_3201_);
lean_dec_ref(v_a_3200_);
return v_res_3208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___boxed(lean_object* v_g_3209_, lean_object* v_prop_3210_, lean_object* v_inst_3211_, lean_object* v_e_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_){
_start:
{
uint8_t v_a_boxed_3221_; lean_object* v_res_3222_; 
v_a_boxed_3221_ = lean_unbox(v_a_3213_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_3209_, v_prop_3210_, v_inst_3211_, v_e_3212_, v_a_boxed_3221_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_);
v_res_3222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3222_, 0, _res.v0);
}
lean_dec(v_a_3219_);
lean_dec_ref(v_a_3218_);
lean_dec(v_a_3217_);
lean_dec_ref(v_a_3216_);
lean_dec(v_a_3215_);
lean_dec_ref(v_a_3214_);
return v_res_3222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst___boxed(lean_object* v_e_3223_, lean_object* v_report_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_){
_start:
{
uint8_t v_report_boxed_3233_; uint8_t v_a_boxed_3234_; lean_object* v_res_3235_; 
v_report_boxed_3233_ = lean_unbox(v_report_3224_);
v_a_boxed_3234_ = lean_unbox(v_a_3225_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v_e_3223_, v_report_boxed_3233_, v_a_boxed_3234_, v_a_3226_, v_a_3227_, v_a_3228_, v_a_3229_, v_a_3230_, v_a_3231_);
v_res_3235_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3235_, 0, _res.v0);
}
lean_dec(v_a_3231_);
lean_dec_ref(v_a_3230_);
lean_dec(v_a_3229_);
lean_dec_ref(v_a_3228_);
lean_dec(v_a_3227_);
lean_dec_ref(v_a_3226_);
return v_res_3235_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec___boxed(lean_object* v_g_3236_, lean_object* v_prop_3237_, lean_object* v_h_3238_, lean_object* v_e_3239_, lean_object* v_a_3240_, lean_object* v_a_3241_, lean_object* v_a_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_, lean_object* v_a_3247_){
_start:
{
uint8_t v_a_boxed_3248_; lean_object* v_res_3249_; 
v_a_boxed_3248_ = lean_unbox(v_a_3240_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v_g_3236_, v_prop_3237_, v_h_3238_, v_e_3239_, v_a_boxed_3248_, v_a_3241_, v_a_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v_res_3249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3249_, 0, _res.v0);
}
lean_dec(v_a_3246_);
lean_dec_ref(v_a_3245_);
lean_dec(v_a_3244_);
lean_dec_ref(v_a_3243_);
lean_dec(v_a_3242_);
lean_dec_ref(v_a_3241_);
return v_res_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___boxed(lean_object* v_e_3250_, lean_object* v_type_3251_, lean_object* v_report_3252_, lean_object* v_a_3253_, lean_object* v_a_3254_, lean_object* v_a_3255_, lean_object* v_a_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_){
_start:
{
uint8_t v_report_boxed_3261_; uint8_t v_a_boxed_3262_; lean_object* v_res_3263_; 
v_report_boxed_3261_ = lean_unbox(v_report_3252_);
v_a_boxed_3262_ = lean_unbox(v_a_3253_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_e_3250_, v_type_3251_, v_report_boxed_3261_, v_a_boxed_3262_, v_a_3254_, v_a_3255_, v_a_3256_, v_a_3257_, v_a_3258_, v_a_3259_);
v_res_3263_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3263_, 0, _res.v0);
}
lean_dec(v_a_3259_);
lean_dec_ref(v_a_3258_);
lean_dec(v_a_3257_);
lean_dec_ref(v_a_3256_);
lean_dec(v_a_3255_);
lean_dec_ref(v_a_3254_);
return v_res_3263_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___boxed(lean_object* v_e_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_){
_start:
{
uint8_t v_a_boxed_3273_; lean_object* v_res_3274_; 
v_a_boxed_3273_ = lean_unbox(v_a_3265_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_3264_, v_a_boxed_3273_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_);
v_res_3274_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3274_, 0, _res.v0);
}
lean_dec(v_a_3271_);
lean_dec_ref(v_a_3270_);
lean_dec(v_a_3269_);
lean_dec_ref(v_a_3268_);
lean_dec(v_a_3267_);
lean_dec_ref(v_a_3266_);
return v_res_3274_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___boxed(lean_object* v_upperBound_3275_, lean_object* v___x_3276_, lean_object* v_f_3277_, lean_object* v___x_3278_, lean_object* v_a_3279_, lean_object* v_b_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
uint8_t v___y_60801__boxed_3289_; lean_object* v_res_3290_; 
v___y_60801__boxed_3289_ = lean_unbox(v___y_3281_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v_upperBound_3275_, v___x_3276_, v_f_3277_, v___x_3278_, v_a_3279_, v_b_3280_, v___y_60801__boxed_3289_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_);
v_res_3290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3290_, 0, _res.v0);
}
lean_dec(v___y_3287_);
lean_dec_ref(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec_ref(v___y_3284_);
lean_dec(v___y_3283_);
lean_dec_ref(v___y_3282_);
lean_dec_ref(v___x_3278_);
lean_dec_ref(v_f_3277_);
lean_dec(v___x_3276_);
lean_dec(v_upperBound_3275_);
return v_res_3290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp___boxed(lean_object* v_g_3291_, lean_object* v_prop_3292_, lean_object* v_h_3293_, lean_object* v_e_3294_, lean_object* v_a_3295_, lean_object* v_a_3296_, lean_object* v_a_3297_, lean_object* v_a_3298_, lean_object* v_a_3299_, lean_object* v_a_3300_, lean_object* v_a_3301_, lean_object* v_a_3302_){
_start:
{
uint8_t v_a_boxed_3303_; lean_object* v_res_3304_; 
v_a_boxed_3303_ = lean_unbox(v_a_3295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(v_g_3291_, v_prop_3292_, v_h_3293_, v_e_3294_, v_a_boxed_3303_, v_a_3296_, v_a_3297_, v_a_3298_, v_a_3299_, v_a_3300_, v_a_3301_);
v_res_3304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3304_, 0, _res.v0);
}
lean_dec(v_a_3301_);
lean_dec_ref(v_a_3300_);
lean_dec(v_a_3299_);
lean_dec_ref(v_a_3298_);
lean_dec(v_a_3297_);
lean_dec_ref(v_a_3296_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce___boxed(lean_object* v_e_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_, lean_object* v_a_3308_, lean_object* v_a_3309_, lean_object* v_a_3310_, lean_object* v_a_3311_, lean_object* v_a_3312_, lean_object* v_a_3313_){
_start:
{
uint8_t v_a_boxed_3314_; lean_object* v_res_3315_; 
v_a_boxed_3314_ = lean_unbox(v_a_3306_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(v_e_3305_, v_a_boxed_3314_, v_a_3307_, v_a_3308_, v_a_3309_, v_a_3310_, v_a_3311_, v_a_3312_);
v_res_3315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3315_, 0, _res.v0);
}
lean_dec(v_a_3312_);
lean_dec_ref(v_a_3311_);
lean_dec(v_a_3310_);
lean_dec_ref(v_a_3309_);
lean_dec(v_a_3308_);
lean_dec_ref(v_a_3307_);
return v_res_3315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___boxed(lean_object* v_e_3316_, lean_object* v_a_3317_, lean_object* v_a_3318_, lean_object* v_a_3319_, lean_object* v_a_3320_, lean_object* v_a_3321_, lean_object* v_a_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_){
_start:
{
uint8_t v_a_boxed_3325_; lean_object* v_res_3326_; 
v_a_boxed_3325_ = lean_unbox(v_a_3317_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_3316_, v_a_boxed_3325_, v_a_3318_, v_a_3319_, v_a_3320_, v_a_3321_, v_a_3322_, v_a_3323_);
v_res_3326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3326_, 0, _res.v0);
}
lean_dec(v_a_3323_);
lean_dec_ref(v_a_3322_);
lean_dec(v_a_3321_);
lean_dec_ref(v_a_3320_);
lean_dec(v_a_3319_);
lean_dec_ref(v_a_3318_);
return v_res_3326_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_3327_ = _args[0];
lean_object* v_snd_3328_ = _args[1];
lean_object* v_a_3329_ = _args[2];
lean_object* v___x_3330_ = _args[3];
lean_object* v_fst_3331_ = _args[4];
lean_object* v_f_3332_ = _args[5];
lean_object* v___x_3333_ = _args[6];
lean_object* v___x_3334_ = _args[7];
lean_object* v___x_3335_ = _args[8];
lean_object* v_____r_3336_ = _args[9];
lean_object* v___y_3337_ = _args[10];
lean_object* v___y_3338_ = _args[11];
lean_object* v___y_3339_ = _args[12];
lean_object* v___y_3340_ = _args[13];
lean_object* v___y_3341_ = _args[14];
lean_object* v___y_3342_ = _args[15];
lean_object* v___y_3343_ = _args[16];
lean_object* v___y_3344_ = _args[17];
_start:
{
uint8_t v___x_61057__boxed_3345_; uint8_t v___y_61062__boxed_3346_; lean_object* v_res_3347_; 
v___x_61057__boxed_3345_ = lean_unbox(v___x_3330_);
v___y_61062__boxed_3346_ = lean_unbox(v___y_3337_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_3327_, v_snd_3328_, v_a_3329_, v___x_61057__boxed_3345_, v_fst_3331_, v_f_3332_, v___x_3333_, v___x_3334_, v___x_3335_, v_____r_3336_, v___y_61062__boxed_3346_, v___y_3338_, v___y_3339_, v___y_3340_, v___y_3341_, v___y_3342_, v___y_3343_);
v_res_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3347_, 0, _res.v0);
}
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec(v___y_3341_);
lean_dec_ref(v___y_3340_);
lean_dec(v___y_3339_);
lean_dec_ref(v___y_3338_);
lean_dec_ref(v___x_3335_);
lean_dec_ref(v___x_3334_);
lean_dec(v___x_3333_);
lean_dec_ref(v_f_3332_);
lean_dec(v_a_3329_);
return v_res_3347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon___boxed(lean_object* v_e_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_, lean_object* v_a_3352_, lean_object* v_a_3353_, lean_object* v_a_3354_, lean_object* v_a_3355_, lean_object* v_a_3356_){
_start:
{
uint8_t v_a_boxed_3357_; lean_object* v_res_3358_; 
v_a_boxed_3357_ = lean_unbox(v_a_3349_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3348_, v_a_boxed_3357_, v_a_3350_, v_a_3351_, v_a_3352_, v_a_3353_, v_a_3354_, v_a_3355_);
v_res_3358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3358_, 0, _res.v0);
}
lean_dec(v_a_3355_);
lean_dec_ref(v_a_3354_);
lean_dec(v_a_3353_);
lean_dec_ref(v_a_3352_);
lean_dec(v_a_3351_);
lean_dec_ref(v_a_3350_);
return v_res_3358_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(lean_object* v_declName_3359_, uint8_t v___y_3360_, lean_object* v___y_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_){
_start:
{
return l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_3359_, v___y_3366_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___boxed(lean_object* v_declName_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_){
_start:
{
uint8_t v___y_62780__boxed_3379_; lean_object* v_res_3380_; 
v___y_62780__boxed_3379_ = lean_unbox(v___y_3371_);
{
struct lean_results_1 _res = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(v_declName_3370_, v___y_62780__boxed_3379_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_);
v_res_3380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3380_, 0, _res.v0);
}
lean_dec(v___y_3377_);
lean_dec_ref(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
return v_res_3380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(lean_object* v_declName_3381_, uint8_t v___y_3382_, lean_object* v___y_3383_, lean_object* v___y_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_3381_, v___y_3388_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___boxed(lean_object* v_declName_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
uint8_t v___y_62810__boxed_3401_; lean_object* v_res_3402_; 
v___y_62810__boxed_3401_ = lean_unbox(v___y_3393_);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(v_declName_3392_, v___y_62810__boxed_3401_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
v_res_3402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3402_, 0, _res.v0);
}
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
return v_res_3402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26(lean_object* v_00_u03b1_3403_, lean_object* v_name_3404_, lean_object* v_type_3405_, lean_object* v_val_3406_, lean_object* v_k_3407_, uint8_t v_nondep_3408_, uint8_t v_kind_3409_, uint8_t v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___redArg(v_name_3404_, v_type_3405_, v_val_3406_, v_k_3407_, v_nondep_3408_, v_kind_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26___boxed(lean_object* v_00_u03b1_3420_, lean_object* v_name_3421_, lean_object* v_type_3422_, lean_object* v_val_3423_, lean_object* v_k_3424_, lean_object* v_nondep_3425_, lean_object* v_kind_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_, lean_object* v___y_3430_, lean_object* v___y_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_){
_start:
{
uint8_t v_nondep_boxed_3435_; uint8_t v_kind_boxed_3436_; uint8_t v___y_62840__boxed_3437_; lean_object* v_res_3438_; 
v_nondep_boxed_3435_ = lean_unbox(v_nondep_3425_);
v_kind_boxed_3436_ = lean_unbox(v_kind_3426_);
v___y_62840__boxed_3437_ = lean_unbox(v___y_3427_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__26(v_00_u03b1_3420_, v_name_3421_, v_type_3422_, v_val_3423_, v_k_3424_, v_nondep_boxed_3435_, v_kind_boxed_3436_, v___y_62840__boxed_3437_, v___y_3428_, v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_, v___y_3433_);
v_res_3438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3438_, 0, _res.v0);
}
lean_dec(v___y_3433_);
lean_dec_ref(v___y_3432_);
lean_dec(v___y_3431_);
lean_dec_ref(v___y_3430_);
lean_dec(v___y_3429_);
lean_dec_ref(v___y_3428_);
return v_res_3438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29(lean_object* v_00_u03b1_3439_, lean_object* v_name_3440_, uint8_t v_bi_3441_, lean_object* v_type_3442_, lean_object* v_k_3443_, uint8_t v_kind_3444_, uint8_t v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___redArg(v_name_3440_, v_bi_3441_, v_type_3442_, v_k_3443_, v_kind_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29___boxed(lean_object* v_00_u03b1_3455_, lean_object* v_name_3456_, lean_object* v_bi_3457_, lean_object* v_type_3458_, lean_object* v_k_3459_, lean_object* v_kind_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_){
_start:
{
uint8_t v_bi_boxed_3469_; uint8_t v_kind_boxed_3470_; uint8_t v___y_62870__boxed_3471_; lean_object* v_res_3472_; 
v_bi_boxed_3469_ = lean_unbox(v_bi_3457_);
v_kind_boxed_3470_ = lean_unbox(v_kind_3460_);
v___y_62870__boxed_3471_ = lean_unbox(v___y_3461_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__29(v_00_u03b1_3455_, v_name_3456_, v_bi_boxed_3469_, v_type_3458_, v_k_3459_, v_kind_boxed_3470_, v___y_62870__boxed_3471_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
v_res_3472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3472_, 0, _res.v0);
}
lean_dec(v___y_3467_);
lean_dec_ref(v___y_3466_);
lean_dec(v___y_3465_);
lean_dec_ref(v___y_3464_);
lean_dec(v___y_3463_);
lean_dec_ref(v___y_3462_);
return v_res_3472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(lean_object* v_00_u03b2_3473_, lean_object* v_m_3474_, lean_object* v_a_3475_){
_start:
{
lean_object* v___x_3476_; 
v___x_3476_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_m_3474_, v_a_3475_);
return v___x_3476_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___boxed(lean_object* v_00_u03b2_3477_, lean_object* v_m_3478_, lean_object* v_a_3479_){
_start:
{
lean_object* v_res_3480_; 
v_res_3480_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(v_00_u03b2_3477_, v_m_3478_, v_a_3479_);
lean_dec_ref(v_a_3479_);
lean_dec_ref(v_m_3478_);
return v_res_3480_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2(lean_object* v_00_u03b2_3481_, lean_object* v_m_3482_, lean_object* v_a_3483_, lean_object* v_b_3484_){
_start:
{
lean_object* v___x_3485_; 
v___x_3485_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_m_3482_, v_a_3483_, v_b_3484_);
return v___x_3485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(lean_object* v_cls_3486_, lean_object* v_msg_3487_, uint8_t v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v_cls_3486_, v_msg_3487_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___boxed(lean_object* v_cls_3498_, lean_object* v_msg_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_){
_start:
{
uint8_t v___y_62904__boxed_3508_; lean_object* v_res_3509_; 
v___y_62904__boxed_3508_ = lean_unbox(v___y_3500_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(v_cls_3498_, v_msg_3499_, v___y_62904__boxed_3508_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_);
v_res_3509_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3509_, 0, _res.v0);
}
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
return v_res_3509_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(lean_object* v_upperBound_3510_, lean_object* v___x_3511_, lean_object* v_f_3512_, lean_object* v___x_3513_, lean_object* v_inst_3514_, lean_object* v_R_3515_, lean_object* v_a_3516_, lean_object* v_b_3517_, lean_object* v_c_3518_, uint8_t v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v_upperBound_3510_, v___x_3511_, v_f_3512_, v___x_3513_, v_a_3516_, v_b_3517_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_3529_ = _args[0];
lean_object* v___x_3530_ = _args[1];
lean_object* v_f_3531_ = _args[2];
lean_object* v___x_3532_ = _args[3];
lean_object* v_inst_3533_ = _args[4];
lean_object* v_R_3534_ = _args[5];
lean_object* v_a_3535_ = _args[6];
lean_object* v_b_3536_ = _args[7];
lean_object* v_c_3537_ = _args[8];
lean_object* v___y_3538_ = _args[9];
lean_object* v___y_3539_ = _args[10];
lean_object* v___y_3540_ = _args[11];
lean_object* v___y_3541_ = _args[12];
lean_object* v___y_3542_ = _args[13];
lean_object* v___y_3543_ = _args[14];
lean_object* v___y_3544_ = _args[15];
lean_object* v___y_3545_ = _args[16];
_start:
{
uint8_t v___y_62938__boxed_3546_; lean_object* v_res_3547_; 
v___y_62938__boxed_3546_ = lean_unbox(v___y_3538_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(v_upperBound_3529_, v___x_3530_, v_f_3531_, v___x_3532_, v_inst_3533_, v_R_3534_, v_a_3535_, v_b_3536_, v_c_3537_, v___y_62938__boxed_3546_, v___y_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_);
v_res_3547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3547_, 0, _res.v0);
}
lean_dec(v___y_3544_);
lean_dec_ref(v___y_3543_);
lean_dec(v___y_3542_);
lean_dec_ref(v___y_3541_);
lean_dec(v___y_3540_);
lean_dec_ref(v___y_3539_);
lean_dec_ref(v___x_3532_);
lean_dec_ref(v_f_3531_);
lean_dec(v___x_3530_);
lean_dec(v_upperBound_3529_);
return v_res_3547_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(lean_object* v_00_u03b2_3548_, lean_object* v_a_3549_, lean_object* v_x_3550_){
_start:
{
lean_object* v___x_3551_; 
v___x_3551_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_3549_, v_x_3550_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___boxed(lean_object* v_00_u03b2_3552_, lean_object* v_a_3553_, lean_object* v_x_3554_){
_start:
{
lean_object* v_res_3555_; 
v_res_3555_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(v_00_u03b2_3552_, v_a_3553_, v_x_3554_);
lean_dec(v_x_3554_);
lean_dec_ref(v_a_3553_);
return v_res_3555_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(lean_object* v_00_u03b2_3556_, lean_object* v_a_3557_, lean_object* v_x_3558_){
_start:
{
uint8_t v___x_3559_; 
v___x_3559_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_3557_, v_x_3558_);
return v___x_3559_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___boxed(lean_object* v_00_u03b2_3560_, lean_object* v_a_3561_, lean_object* v_x_3562_){
_start:
{
uint8_t v_res_3563_; lean_object* v_r_3564_; 
v_res_3563_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(v_00_u03b2_3560_, v_a_3561_, v_x_3562_);
lean_dec(v_x_3562_);
lean_dec_ref(v_a_3561_);
v_r_3564_ = lean_box(v_res_3563_);
return v_r_3564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14(lean_object* v_00_u03b2_3565_, lean_object* v_data_3566_){
_start:
{
lean_object* v___x_3567_; 
v___x_3567_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(v_data_3566_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15(lean_object* v_00_u03b2_3568_, lean_object* v_a_3569_, lean_object* v_b_3570_, lean_object* v_x_3571_){
_start:
{
lean_object* v___x_3572_; 
v___x_3572_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_3569_, v_b_3570_, v_x_3571_);
return v___x_3572_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31(lean_object* v_00_u03b2_3573_, lean_object* v_i_3574_, lean_object* v_source_3575_, lean_object* v_target_3576_){
_start:
{
lean_object* v___x_3577_; 
v___x_3577_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(v_i_3574_, v_source_3575_, v_target_3576_);
return v___x_3577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35(lean_object* v_00_u03b2_3578_, lean_object* v_x_3579_, lean_object* v_x_3580_){
_start:
{
lean_object* v___x_3581_; 
v___x_3581_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__35___redArg(v_x_3579_, v_x_3580_);
return v___x_3581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Canon_isSupport(lean_object* v_pinfos_3582_, lean_object* v_i_3583_, lean_object* v_arg_3584_, lean_object* v_a_3585_, lean_object* v_a_3586_, lean_object* v_a_3587_, lean_object* v_a_3588_){
_start:
{
lean_object* v___y_3590_; uint8_t v___y_3591_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v_pinfos_3582_, v_i_3583_, v_arg_3584_, v_a_3585_, v_a_3586_, v_a_3587_, v_a_3588_);
v___y_3590_ = _res.v0;
v___y_3591_ = _res.v1;
}
if (v___y_3591_ == 0)
{
uint8_t v___x_3592_; 
v___x_3592_ = lean_unbox(v___y_3590_);
lean_dec(v___y_3590_);
if (v___x_3592_ == 3)
{
uint8_t v___x_3593_; uint8_t v_tag_3594_; lean_object* v___x_3595_; 
v___x_3593_ = 0;
v_tag_3594_ = 0;
v___x_3595_ = lean_box(v___x_3593_);
struct lean_results_1 _res = {v___x_3595_, v_tag_3594_};
return _res;
}
else
{
uint8_t v___x_3596_; uint8_t v_tag_3597_; lean_object* v___x_3598_; 
v___x_3596_ = 1;
v_tag_3597_ = 0;
v___x_3598_ = lean_box(v___x_3596_);
struct lean_results_1 _res = {v___x_3598_, v_tag_3597_};
return _res;
}
}
else
{
uint8_t v_tag_3599_; 
v_tag_3599_ = 1;
struct lean_results_1 _res = {v___y_3590_, v_tag_3599_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport___boxed(lean_object* v_pinfos_3600_, lean_object* v_i_3601_, lean_object* v_arg_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_, lean_object* v_a_3606_, lean_object* v_a_3607_){
_start:
{
lean_object* v_res_3608_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Canon_isSupport(v_pinfos_3600_, v_i_3601_, v_arg_3602_, v_a_3603_, v_a_3604_, v_a_3605_, v_a_3606_);
v_res_3608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3608_, 0, _res.v0);
}
lean_dec(v_a_3606_);
lean_dec_ref(v_a_3605_);
lean_dec(v_a_3604_);
lean_dec_ref(v_a_3603_);
lean_dec(v_i_3601_);
lean_dec_ref(v_pinfos_3600_);
return v_res_3608_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(lean_object* v_category_3609_, lean_object* v_opts_3610_, lean_object* v_act_3611_, lean_object* v_decl_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_){
_start:
{
lean_object* v___x_3620_; 
lean_inc(v___y_3618_);
lean_inc_ref(v___y_3617_);
lean_inc(v___y_3616_);
lean_inc_ref(v___y_3615_);
lean_inc(v___y_3614_);
lean_inc_ref(v___y_3613_);
v___x_3620_ = lean_apply_6(v_act_3611_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_);
return l_Lean_profileitIOUnsafe___redArg(v_category_3609_, v_opts_3610_, v___x_3620_, v_decl_3612_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg___boxed(lean_object* v_category_3623_, lean_object* v_opts_3624_, lean_object* v_act_3625_, lean_object* v_decl_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_){
_start:
{
lean_object* v_res_3634_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v_category_3623_, v_opts_3624_, v_act_3625_, v_decl_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_);
v_res_3634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3634_, 0, _res.v0);
}
lean_dec(v___y_3632_);
lean_dec_ref(v___y_3631_);
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3629_);
lean_dec(v___y_3628_);
lean_dec_ref(v___y_3627_);
lean_dec_ref(v_opts_3624_);
lean_dec_ref(v_category_3623_);
return v_res_3634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(lean_object* v_00_u03b1_3635_, lean_object* v_category_3636_, lean_object* v_opts_3637_, lean_object* v_act_3638_, lean_object* v_decl_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_){
_start:
{
return l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v_category_3636_, v_opts_3637_, v_act_3638_, v_decl_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_);
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___boxed(lean_object* v_00_u03b1_3649_, lean_object* v_category_3650_, lean_object* v_opts_3651_, lean_object* v_act_3652_, lean_object* v_decl_3653_, lean_object* v___y_3654_, lean_object* v___y_3655_, lean_object* v___y_3656_, lean_object* v___y_3657_, lean_object* v___y_3658_, lean_object* v___y_3659_, lean_object* v___y_3660_){
_start:
{
lean_object* v_res_3661_; 
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(v_00_u03b1_3649_, v_category_3650_, v_opts_3651_, v_act_3652_, v_decl_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_);
v_res_3661_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3661_, 0, _res.v0);
}
lean_dec(v___y_3659_);
lean_dec_ref(v___y_3658_);
lean_dec(v___y_3657_);
lean_dec_ref(v___y_3656_);
lean_dec(v___y_3655_);
lean_dec_ref(v___y_3654_);
lean_dec_ref(v_opts_3651_);
lean_dec_ref(v_category_3650_);
return v_res_3661_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_canon___lam__0(uint8_t v___x_3662_, lean_object* v_e_3663_, uint8_t v___x_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_){
_start:
{
lean_object* v___y_3673_; lean_object* v___x_3676_; uint8_t v_transparency_3677_; uint8_t v___x_3678_; 
v___x_3676_ = l_Lean_Meta_Context_config(v___y_3667_);
v_transparency_3677_ = lean_ctor_get_uint8(v___x_3676_, 9);
lean_dec_ref(v___x_3676_);
v___x_3678_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3677_, v___x_3662_);
if (v___x_3678_ == 0)
{
lean_object* v_keyedConfig_3679_; uint8_t v_trackZetaDelta_3680_; lean_object* v_zetaDeltaSet_3681_; lean_object* v_lctx_3682_; lean_object* v_localInstances_3683_; lean_object* v_defEqCtx_x3f_3684_; lean_object* v_synthPendingDepth_3685_; lean_object* v_customCanUnfoldPredicate_x3f_3686_; uint8_t v_univApprox_3687_; uint8_t v_inTypeClassResolution_3688_; uint8_t v_cacheInferType_3689_; lean_object* v___x_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; 
v_keyedConfig_3679_ = lean_ctor_get(v___y_3667_, 0);
v_trackZetaDelta_3680_ = lean_ctor_get_uint8(v___y_3667_, sizeof(void*)*7);
v_zetaDeltaSet_3681_ = lean_ctor_get(v___y_3667_, 1);
v_lctx_3682_ = lean_ctor_get(v___y_3667_, 2);
v_localInstances_3683_ = lean_ctor_get(v___y_3667_, 3);
v_defEqCtx_x3f_3684_ = lean_ctor_get(v___y_3667_, 4);
v_synthPendingDepth_3685_ = lean_ctor_get(v___y_3667_, 5);
v_customCanUnfoldPredicate_x3f_3686_ = lean_ctor_get(v___y_3667_, 6);
v_univApprox_3687_ = lean_ctor_get_uint8(v___y_3667_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3688_ = lean_ctor_get_uint8(v___y_3667_, sizeof(void*)*7 + 2);
v_cacheInferType_3689_ = lean_ctor_get_uint8(v___y_3667_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3679_);
v___x_3690_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3662_, v_keyedConfig_3679_);
lean_inc(v_customCanUnfoldPredicate_x3f_3686_);
lean_inc(v_synthPendingDepth_3685_);
lean_inc(v_defEqCtx_x3f_3684_);
lean_inc_ref(v_localInstances_3683_);
lean_inc_ref(v_lctx_3682_);
lean_inc(v_zetaDeltaSet_3681_);
v___x_3691_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3691_, 0, v___x_3690_);
lean_ctor_set(v___x_3691_, 1, v_zetaDeltaSet_3681_);
lean_ctor_set(v___x_3691_, 2, v_lctx_3682_);
lean_ctor_set(v___x_3691_, 3, v_localInstances_3683_);
lean_ctor_set(v___x_3691_, 4, v_defEqCtx_x3f_3684_);
lean_ctor_set(v___x_3691_, 5, v_synthPendingDepth_3685_);
lean_ctor_set(v___x_3691_, 6, v_customCanUnfoldPredicate_x3f_3686_);
lean_ctor_set_uint8(v___x_3691_, sizeof(void*)*7, v_trackZetaDelta_3680_);
lean_ctor_set_uint8(v___x_3691_, sizeof(void*)*7 + 1, v_univApprox_3687_);
lean_ctor_set_uint8(v___x_3691_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3688_);
lean_ctor_set_uint8(v___x_3691_, sizeof(void*)*7 + 3, v_cacheInferType_3689_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3663_, v___x_3664_, v___y_3665_, v___y_3666_, v___x_3691_, v___y_3668_, v___y_3669_, v___y_3670_);
v___x_3692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3692_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3691_, 7);
v___y_3673_ = v___x_3692_;
goto v___jp_3672_;
}
else
{
lean_object* v___x_3693_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3663_, v___x_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_);
v___x_3693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3693_, 0, _res.v0);
}
v___y_3673_ = v___x_3693_;
goto v___jp_3672_;
}
v___jp_3672_:
{
if (lean_ptr_tag(v___y_3673_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3673_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3673_);
lean_dec_ref(v___y_3673_);
return _res;
}
else
{
lean_object* v_a_3674_; uint8_t v_tag_3675_; 
v_a_3674_ = lean_ctor_get(v___y_3673_, 0);
lean_inc(v_a_3674_);
lean_dec_ref_known(v___y_3673_, 1);
v_tag_3675_ = 1;
struct lean_results_1 _res = {v_a_3674_, v_tag_3675_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0___boxed(lean_object* v___x_3694_, lean_object* v_e_3695_, lean_object* v___x_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_){
_start:
{
uint8_t v___x_1915__boxed_3704_; uint8_t v___x_1916__boxed_3705_; lean_object* v_res_3706_; 
v___x_1915__boxed_3704_ = lean_unbox(v___x_3694_);
v___x_1916__boxed_3705_ = lean_unbox(v___x_3696_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon___lam__0(v___x_1915__boxed_3704_, v_e_3695_, v___x_1916__boxed_3705_, v___y_3697_, v___y_3698_, v___y_3699_, v___y_3700_, v___y_3701_, v___y_3702_);
v_res_3706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3706_, 0, _res.v0);
}
lean_dec(v___y_3702_);
lean_dec_ref(v___y_3701_);
lean_dec(v___y_3700_);
lean_dec_ref(v___y_3699_);
lean_dec(v___y_3698_);
lean_dec_ref(v___y_3697_);
return v_res_3706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object* v_e_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
lean_object* v___x_3716_; lean_object* v___x_3717_; uint8_t v___x_3718_; uint8_t v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___f_3722_; lean_object* v___x_3723_; lean_object* v___y_3724_; uint8_t v___y_3725_; 
v___x_3716_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_3713_);
v___x_3717_ = ((lean_object*)(l_Lean_Meta_Sym_canon___closed__0));
v___x_3718_ = 0;
v___x_3719_ = 2;
v___x_3720_ = lean_box(v___x_3719_);
v___x_3721_ = lean_box(v___x_3718_);
v___f_3722_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_canon___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3722_, 0, v___x_3720_);
lean_closure_set(v___f_3722_, 1, v_e_3708_);
lean_closure_set(v___f_3722_, 2, v___x_3721_);
v___x_3723_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v___x_3717_, v___x_3716_, v___f_3722_, v___x_3723_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_, v_a_3714_);
v___y_3724_ = _res.v0;
v___y_3725_ = _res.v1;
}
lean_dec_ref(v___x_3716_);
struct lean_results_1 _res = {v___y_3724_, v___y_3725_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___boxed(lean_object* v_e_3726_, lean_object* v_a_3727_, lean_object* v_a_3728_, lean_object* v_a_3729_, lean_object* v_a_3730_, lean_object* v_a_3731_, lean_object* v_a_3732_, lean_object* v_a_3733_){
_start:
{
lean_object* v_res_3734_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_e_3726_, v_a_3727_, v_a_3728_, v_a_3729_, v_a_3730_, v_a_3731_, v_a_3732_);
v_res_3734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3734_, 0, _res.v0);
}
lean_dec(v_a_3732_);
lean_dec_ref(v_a_3731_);
lean_dec(v_a_3730_);
lean_dec_ref(v_a_3729_);
lean_dec(v_a_3728_);
lean_dec_ref(v_a_3727_);
return v_res_3734_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Canon(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult_default = _init_l_Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult_default();
l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult = _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Canon(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_EvalNum(uint8_t builtin);
lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Eta(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Canon(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_EvalNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Eta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Canon(builtin);
}
#ifdef __cplusplus
}
#endif
