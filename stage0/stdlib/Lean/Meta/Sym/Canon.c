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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
uint8_t l_Lean_Meta_isMatcherCore(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFunInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
lean_object* l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Meta_Sym_isDefEqI___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isTypeFormer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_ParamInfo_isImplicit(lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
double lean_float_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstOfNatInt___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* l_Lean_Meta_Structural_isInstOfNatNat___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkType;
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getBitVecValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
lean_object* l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLitValueModulus_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isCharLit(lean_object*);
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_reduceProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_SymM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_isOffset_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNatAdd(lean_object*, lean_object*);
lean_object* l_Lean_Meta_reduceMatcher_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isLambda(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_Expr_isBoolTrue(lean_object*);
uint8_t l_Lean_Expr_isBoolFalse(lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_etaReduce(lean_object*);
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Lean_Expr_eqv___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_profileitIOUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__0_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_eqv___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "\nfailed to synthesize"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "nestedProof"};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__0 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value;
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__6_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value_aux_1),((lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__0_value),LEAN_SCALAR_PTR_LITERAL(182, 140, 29, 19, 223, 104, 218, 25)}};
static const lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1 = (const lean_object*)&l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1_value;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "cond"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__0_value),LEAN_SCALAR_PTR_LITERAL(130, 140, 200, 235, 144, 197, 118, 1)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "proj expected"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "_private.Lean.Expr.0.Lean.Expr.updateProj!Impl"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_canon___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "sym canon"};
static const lean_object* l_Lean_Meta_Sym_canon___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_canon___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_78_; uint8_t v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_78_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_79_ = 0;
v___x_80_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__32_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_81_ = l_Lean_registerTraceClass(v___x_78_, v___x_79_, v___x_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2____boxed(lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_();
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f(lean_object* v_e_89_){
_start:
{
lean_object* v_e_91_; lean_object* v___x_107_; 
v___x_107_ = l_Lean_Expr_consumeMData(v_e_89_);
lean_dec_ref(v_e_89_);
if (lean_obj_tag(v___x_107_) == 9)
{
lean_object* v_a_108_; 
v_a_108_ = lean_ctor_get(v___x_107_, 0);
lean_inc_ref(v_a_108_);
if (lean_obj_tag(v_a_108_) == 0)
{
lean_object* v_val_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_116_; 
lean_dec_ref_known(v___x_107_, 1);
v_val_109_ = lean_ctor_get(v_a_108_, 0);
v_isSharedCheck_116_ = !lean_is_exclusive(v_a_108_);
if (v_isSharedCheck_116_ == 0)
{
v___x_111_ = v_a_108_;
v_isShared_112_ = v_isSharedCheck_116_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_val_109_);
lean_dec(v_a_108_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_116_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_114_; 
if (v_isShared_112_ == 0)
{
lean_ctor_set_tag(v___x_111_, 1);
v___x_114_ = v___x_111_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v_val_109_);
v___x_114_ = v_reuseFailAlloc_115_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
return v___x_114_;
}
}
}
else
{
lean_dec_ref(v_a_108_);
v_e_91_ = v___x_107_;
goto v___jp_90_;
}
}
else
{
v_e_91_ = v___x_107_;
goto v___jp_90_;
}
v___jp_90_:
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = l_Lean_Expr_cleanupAnnotations(v_e_91_);
lean_dec_ref(v_e_91_);
v___x_93_ = l_Lean_Expr_isApp(v___x_92_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
lean_dec_ref(v___x_92_);
v___x_94_ = lean_box(0);
return v___x_94_;
}
else
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = l_Lean_Expr_appFnCleanup___redArg(v___x_92_);
lean_dec_ref(v___x_92_);
v___x_96_ = l_Lean_Expr_isApp(v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
lean_dec_ref(v___x_95_);
v___x_97_ = lean_box(0);
return v___x_97_;
}
else
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = l_Lean_Expr_appFnCleanup___redArg(v___x_95_);
v___x_99_ = l_Lean_Expr_isApp(v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; 
lean_dec_ref(v___x_98_);
lean_dec_ref(v___x_95_);
v___x_100_ = lean_box(0);
return v___x_100_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_101_ = l_Lean_Expr_appFnCleanup___redArg(v___x_98_);
lean_dec_ref(v___x_98_);
v___x_102_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_103_ = l_Lean_Expr_isConstOf(v___x_101_, v___x_102_);
lean_dec_ref(v___x_101_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; 
lean_dec_ref(v___x_95_);
v___x_104_ = lean_box(0);
return v___x_104_;
}
else
{
lean_object* v_arg_105_; 
v_arg_105_ = lean_ctor_get(v___x_95_, 1);
lean_inc_ref(v_arg_105_);
lean_dec_ref(v___x_95_);
v_e_89_ = v_arg_105_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(lean_object* v_args_123_, lean_object* v_a_124_){
_start:
{
uint8_t v___y_130_; lean_object* v___y_131_; lean_object* v___y_135_; uint8_t v___y_136_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v_args_165_; uint8_t v_modified_166_; lean_object* v___y_167_; lean_object* v___x_195_; lean_object* v___x_196_; uint8_t v_modified_197_; 
v___x_195_ = lean_array_get_size(v_args_123_);
v___x_196_ = lean_unsigned_to_nat(3u);
v_modified_197_ = lean_nat_dec_eq(v___x_195_, v___x_196_);
if (v_modified_197_ == 0)
{
lean_dec_ref(v_args_123_);
goto v___jp_126_;
}
else
{
uint8_t v_modified_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v_modified_198_ = 0;
v___x_199_ = lean_unsigned_to_nat(1u);
v___x_200_ = lean_array_fget_borrowed(v_args_123_, v___x_199_);
v___x_201_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_202_ = l_Lean_Expr_isAppOf(v___x_200_, v___x_201_);
if (v___x_202_ == 0)
{
v_args_165_ = v_args_123_;
v_modified_166_ = v_modified_198_;
v___y_167_ = v_a_124_;
goto v___jp_164_;
}
else
{
lean_object* v___x_203_; 
lean_inc(v___x_200_);
v___x_203_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f(v___x_200_);
if (lean_obj_tag(v___x_203_) == 0)
{
v_args_165_ = v_args_123_;
v_modified_166_ = v_modified_198_;
v___y_167_ = v_a_124_;
goto v___jp_164_;
}
else
{
lean_object* v_val_204_; lean_object* v___x_205_; lean_object* v_args_206_; 
v_val_204_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v___x_203_, 1);
v___x_205_ = l_Lean_mkRawNatLit(v_val_204_);
v_args_206_ = lean_array_fset(v_args_123_, v___x_199_, v___x_205_);
v_args_165_ = v_args_206_;
v_modified_166_ = v_modified_197_;
v___y_167_ = v_a_124_;
goto v___jp_164_;
}
}
}
v___jp_126_:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = lean_box(0);
v___x_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
return v___x_128_;
}
v___jp_129_:
{
if (v___y_130_ == 0)
{
lean_dec_ref(v___y_131_);
goto v___jp_126_;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; 
v___x_132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_132_, 0, v___y_131_);
v___x_133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_133_, 0, v___x_132_);
return v___x_133_;
}
}
v___jp_134_:
{
lean_object* v___x_139_; 
v___x_139_ = l_Lean_Meta_Structural_isInstOfNatInt___redArg(v___y_137_, v___y_135_);
if (lean_obj_tag(v___x_139_) == 0)
{
lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_155_; 
v_a_140_ = lean_ctor_get(v___x_139_, 0);
v_isSharedCheck_155_ = !lean_is_exclusive(v___x_139_);
if (v_isSharedCheck_155_ == 0)
{
v___x_142_ = v___x_139_;
v_isShared_143_ = v_isSharedCheck_155_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_139_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_155_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
uint8_t v___x_144_; 
v___x_144_ = lean_unbox(v_a_140_);
lean_dec(v_a_140_);
if (v___x_144_ == 0)
{
lean_del_object(v___x_142_);
v___y_130_ = v___y_136_;
v___y_131_ = v___y_138_;
goto v___jp_129_;
}
else
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; 
v___x_145_ = lean_unsigned_to_nat(0u);
v___x_146_ = lean_array_fget_borrowed(v___y_138_, v___x_145_);
v___x_147_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__1));
v___x_148_ = l_Lean_Expr_isConstOf(v___x_146_, v___x_147_);
if (v___x_148_ == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_153_; 
v___x_149_ = l_Lean_Int_mkType;
v___x_150_ = lean_array_fset(v___y_138_, v___x_145_, v___x_149_);
v___x_151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_151_, 0, v___x_150_);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 0, v___x_151_);
v___x_153_ = v___x_142_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
else
{
lean_del_object(v___x_142_);
v___y_130_ = v___y_136_;
v___y_131_ = v___y_138_;
goto v___jp_129_;
}
}
}
}
else
{
lean_object* v_a_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_163_; 
lean_dec_ref(v___y_138_);
v_a_156_ = lean_ctor_get(v___x_139_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_139_);
if (v_isSharedCheck_163_ == 0)
{
v___x_158_ = v___x_139_;
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_a_156_);
lean_dec(v___x_139_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_a_156_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
v___jp_164_:
{
lean_object* v___x_168_; lean_object* v_inst_169_; lean_object* v___x_170_; 
v___x_168_ = lean_unsigned_to_nat(2u);
v_inst_169_ = lean_array_fget_borrowed(v_args_165_, v___x_168_);
lean_inc(v_inst_169_);
v___x_170_ = l_Lean_Meta_Structural_isInstOfNatNat___redArg(v_inst_169_, v___y_167_);
if (lean_obj_tag(v___x_170_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_186_; 
v_a_171_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_186_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_186_ == 0)
{
v___x_173_ = v___x_170_;
v_isShared_174_ = v_isSharedCheck_186_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_a_171_);
lean_dec(v___x_170_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_186_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
uint8_t v___x_175_; 
v___x_175_ = lean_unbox(v_a_171_);
lean_dec(v_a_171_);
if (v___x_175_ == 0)
{
lean_inc(v_inst_169_);
lean_del_object(v___x_173_);
v___y_135_ = v___y_167_;
v___y_136_ = v_modified_166_;
v___y_137_ = v_inst_169_;
v___y_138_ = v_args_165_;
goto v___jp_134_;
}
else
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_176_ = lean_unsigned_to_nat(0u);
v___x_177_ = lean_array_fget_borrowed(v_args_165_, v___x_176_);
v___x_178_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3));
v___x_179_ = l_Lean_Expr_isConstOf(v___x_177_, v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_184_; 
v___x_180_ = l_Lean_Nat_mkType;
v___x_181_ = lean_array_fset(v_args_165_, v___x_176_, v___x_180_);
v___x_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_182_);
v___x_184_ = v___x_173_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_182_);
v___x_184_ = v_reuseFailAlloc_185_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
return v___x_184_;
}
}
else
{
lean_inc(v_inst_169_);
lean_del_object(v___x_173_);
v___y_135_ = v___y_167_;
v___y_136_ = v_modified_166_;
v___y_137_ = v_inst_169_;
v___y_138_ = v_args_165_;
goto v___jp_134_;
}
}
}
}
else
{
lean_object* v_a_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_194_; 
lean_dec_ref(v_args_165_);
v_a_187_ = lean_ctor_get(v___x_170_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_194_ == 0)
{
v___x_189_ = v___x_170_;
v_isShared_190_ = v_isSharedCheck_194_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_a_187_);
lean_dec(v___x_170_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_194_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_192_; 
if (v_isShared_190_ == 0)
{
v___x_192_ = v___x_189_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_a_187_);
v___x_192_ = v_reuseFailAlloc_193_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
return v___x_192_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___boxed(lean_object* v_args_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v_args_207_, v_a_208_);
lean_dec(v_a_208_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(lean_object* v_args_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___x_217_; 
v___x_217_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v_args_211_, v_a_213_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___boxed(lean_object* v_args_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f(v_args_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
return v_res_224_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_228_ = lean_box(0);
v___x_229_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__1));
v___x_230_ = l_Lean_mkConst(v___x_229_, v___x_228_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(lean_object* v_e_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v___x_237_; 
v___x_237_ = l_Lean_Meta_getBitVecValue_x3f(v_e_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
if (lean_obj_tag(v___x_237_) == 0)
{
lean_object* v_a_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_276_; 
v_a_238_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_276_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_276_ == 0)
{
v___x_240_ = v___x_237_;
v_isShared_241_ = v_isSharedCheck_276_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_a_238_);
lean_dec(v___x_237_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_276_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
if (lean_obj_tag(v_a_238_) == 0)
{
lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_242_ = lean_box(0);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 0, v___x_242_);
v___x_244_ = v___x_240_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v___x_242_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
else
{
lean_object* v_val_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_275_; 
lean_del_object(v___x_240_);
v_val_246_ = lean_ctor_get(v_a_238_, 0);
v_isSharedCheck_275_ = !lean_is_exclusive(v_a_238_);
if (v_isSharedCheck_275_ == 0)
{
v___x_248_ = v_a_238_;
v_isShared_249_ = v_isSharedCheck_275_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_val_246_);
lean_dec(v_a_238_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_275_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v_fst_250_; lean_object* v_snd_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; 
v_fst_250_ = lean_ctor_get(v_val_246_, 0);
lean_inc(v_fst_250_);
v_snd_251_ = lean_ctor_get(v_val_246_, 1);
lean_inc(v_snd_251_);
lean_dec(v_val_246_);
v___x_252_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2);
v___x_253_ = l_Lean_mkNatLit(v_fst_250_);
v___x_254_ = l_Lean_Expr_app___override(v___x_252_, v___x_253_);
v___x_255_ = l_Lean_Meta_mkNumeral(v___x_254_, v_snd_251_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
if (lean_obj_tag(v___x_255_) == 0)
{
lean_object* v_a_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_266_; 
v_a_256_ = lean_ctor_get(v___x_255_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_266_ == 0)
{
v___x_258_ = v___x_255_;
v_isShared_259_ = v_isSharedCheck_266_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_a_256_);
lean_dec(v___x_255_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_266_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v___x_261_; 
if (v_isShared_249_ == 0)
{
lean_ctor_set(v___x_248_, 0, v_a_256_);
v___x_261_ = v___x_248_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_a_256_);
v___x_261_ = v_reuseFailAlloc_265_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
lean_object* v___x_263_; 
if (v_isShared_259_ == 0)
{
lean_ctor_set(v___x_258_, 0, v___x_261_);
v___x_263_ = v___x_258_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
else
{
lean_object* v_a_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_274_; 
lean_del_object(v___x_248_);
v_a_267_ = lean_ctor_get(v___x_255_, 0);
v_isSharedCheck_274_ = !lean_is_exclusive(v___x_255_);
if (v_isSharedCheck_274_ == 0)
{
v___x_269_ = v___x_255_;
v_isShared_270_ = v_isSharedCheck_274_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_a_267_);
lean_dec(v___x_255_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_274_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_272_; 
if (v_isShared_270_ == 0)
{
v___x_272_ = v___x_269_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_a_267_);
v___x_272_ = v_reuseFailAlloc_273_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
return v___x_272_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_284_; 
v_a_277_ = lean_ctor_get(v___x_237_, 0);
v_isSharedCheck_284_ = !lean_is_exclusive(v___x_237_);
if (v_isSharedCheck_284_ == 0)
{
v___x_279_ = v___x_237_;
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_a_277_);
lean_dec(v___x_237_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_284_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_282_; 
if (v_isShared_280_ == 0)
{
v___x_282_ = v___x_279_;
goto v_reusejp_281_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v_a_277_);
v___x_282_ = v_reuseFailAlloc_283_;
goto v_reusejp_281_;
}
v_reusejp_281_:
{
return v___x_282_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___boxed(lean_object* v_e_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
return v_res_291_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; 
v___x_309_ = lean_box(0);
v___x_310_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__7));
v___x_311_ = l_Lean_mkConst(v___x_310_, v___x_309_);
return v___x_311_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_312_ = lean_box(0);
v___x_313_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_314_ = l_Lean_mkConst(v___x_313_, v___x_312_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f(lean_object* v_e_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v___x_324_; 
lean_inc_ref(v_e_315_);
v___x_324_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_315_, v_a_317_);
if (lean_obj_tag(v___x_324_) == 0)
{
lean_object* v_a_325_; lean_object* v___x_327_; uint8_t v_isShared_328_; uint8_t v_isSharedCheck_578_; 
v_a_325_ = lean_ctor_get(v___x_324_, 0);
v_isSharedCheck_578_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_578_ == 0)
{
v___x_327_ = v___x_324_;
v_isShared_328_ = v_isSharedCheck_578_;
goto v_resetjp_326_;
}
else
{
lean_inc(v_a_325_);
lean_dec(v___x_324_);
v___x_327_ = lean_box(0);
v_isShared_328_ = v_isSharedCheck_578_;
goto v_resetjp_326_;
}
v_resetjp_326_:
{
lean_object* v___x_329_; uint8_t v___x_330_; 
v___x_329_ = l_Lean_Expr_cleanupAnnotations(v_a_325_);
lean_dec(v_a_325_);
v___x_330_ = l_Lean_Expr_isApp(v___x_329_);
if (v___x_330_ == 0)
{
lean_dec_ref(v___x_329_);
lean_del_object(v___x_327_);
lean_dec_ref(v_e_315_);
goto v___jp_321_;
}
else
{
lean_object* v_arg_331_; lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v_arg_331_ = lean_ctor_get(v___x_329_, 1);
lean_inc_ref(v_arg_331_);
v___x_332_ = l_Lean_Expr_appFnCleanup___redArg(v___x_329_);
lean_dec_ref(v___x_329_);
v___x_333_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_334_ = l_Lean_Expr_isConstOf(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
uint8_t v___x_335_; 
lean_del_object(v___x_327_);
v___x_335_ = l_Lean_Expr_isApp(v___x_332_);
if (v___x_335_ == 0)
{
lean_dec_ref(v___x_332_);
lean_dec_ref(v_arg_331_);
lean_dec_ref(v_e_315_);
goto v___jp_321_;
}
else
{
lean_object* v_arg_336_; lean_object* v___x_337_; lean_object* v___x_338_; uint8_t v___x_339_; 
v_arg_336_ = lean_ctor_get(v___x_332_, 1);
lean_inc_ref(v_arg_336_);
v___x_337_ = l_Lean_Expr_appFnCleanup___redArg(v___x_332_);
lean_dec_ref(v___x_332_);
v___x_338_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2));
v___x_339_ = l_Lean_Expr_isConstOf(v___x_337_, v___x_338_);
if (v___x_339_ == 0)
{
uint8_t v___x_340_; 
v___x_340_ = l_Lean_Expr_isApp(v___x_337_);
if (v___x_340_ == 0)
{
lean_dec_ref(v___x_337_);
lean_dec_ref(v_arg_336_);
lean_dec_ref(v_arg_331_);
lean_dec_ref(v_e_315_);
goto v___jp_321_;
}
else
{
lean_object* v_arg_341_; lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v_arg_341_ = lean_ctor_get(v___x_337_, 1);
lean_inc_ref(v_arg_341_);
v___x_342_ = l_Lean_Expr_appFnCleanup___redArg(v___x_337_);
lean_dec_ref(v___x_337_);
v___x_343_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_344_ = l_Lean_Expr_isConstOf(v___x_342_, v___x_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; uint8_t v___x_346_; 
lean_dec_ref(v_arg_336_);
v___x_345_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4));
v___x_346_ = l_Lean_Expr_isConstOf(v___x_342_, v___x_345_);
if (v___x_346_ == 0)
{
lean_object* v___x_347_; uint8_t v___x_348_; 
lean_dec_ref(v_arg_341_);
lean_dec_ref(v_arg_331_);
v___x_347_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6));
v___x_348_ = l_Lean_Expr_isConstOf(v___x_342_, v___x_347_);
lean_dec_ref(v___x_342_);
if (v___x_348_ == 0)
{
lean_dec_ref(v_e_315_);
goto v___jp_321_;
}
else
{
lean_object* v___x_349_; 
v___x_349_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
return v___x_349_;
}
}
else
{
lean_object* v___x_350_; 
lean_dec_ref(v___x_342_);
lean_dec_ref(v_e_315_);
v___x_350_ = l_Lean_Meta_getNatValue_x3f(v_arg_341_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec_ref(v_arg_341_);
if (lean_obj_tag(v___x_350_) == 0)
{
lean_object* v_a_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_413_; 
v_a_351_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_413_ == 0)
{
v___x_353_ = v___x_350_;
v_isShared_354_ = v_isSharedCheck_413_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_a_351_);
lean_dec(v___x_350_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_413_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
if (lean_obj_tag(v_a_351_) == 0)
{
lean_object* v___x_355_; lean_object* v___x_357_; 
lean_dec_ref(v_arg_331_);
v___x_355_ = lean_box(0);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_355_);
v___x_357_ = v___x_353_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_355_);
v___x_357_ = v_reuseFailAlloc_358_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
return v___x_357_;
}
}
else
{
lean_object* v_val_359_; lean_object* v___x_360_; 
lean_del_object(v___x_353_);
v_val_359_ = lean_ctor_get(v_a_351_, 0);
lean_inc(v_val_359_);
lean_dec_ref_known(v_a_351_, 1);
v___x_360_ = l_Lean_Meta_getNatValue_x3f(v_arg_331_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec_ref(v_arg_331_);
if (lean_obj_tag(v___x_360_) == 0)
{
lean_object* v_a_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_404_; 
v_a_361_ = lean_ctor_get(v___x_360_, 0);
v_isSharedCheck_404_ = !lean_is_exclusive(v___x_360_);
if (v_isSharedCheck_404_ == 0)
{
v___x_363_ = v___x_360_;
v_isShared_364_ = v_isSharedCheck_404_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_a_361_);
lean_dec(v___x_360_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_404_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
if (lean_obj_tag(v_a_361_) == 0)
{
lean_object* v___x_365_; lean_object* v___x_367_; 
lean_dec(v_val_359_);
v___x_365_ = lean_box(0);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 0, v___x_365_);
v___x_367_ = v___x_363_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_368_; 
v_reuseFailAlloc_368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_368_, 0, v___x_365_);
v___x_367_ = v_reuseFailAlloc_368_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
return v___x_367_;
}
}
else
{
lean_object* v_val_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_403_; 
v_val_369_ = lean_ctor_get(v_a_361_, 0);
v_isSharedCheck_403_ = !lean_is_exclusive(v_a_361_);
if (v_isSharedCheck_403_ == 0)
{
v___x_371_ = v_a_361_;
v_isShared_372_ = v_isSharedCheck_403_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_val_369_);
lean_dec(v_a_361_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_403_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_nat_dec_eq(v_val_359_, v___x_373_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
lean_del_object(v___x_363_);
v___x_375_ = lean_obj_once(&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8, &l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8_once, _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__8);
lean_inc(v_val_359_);
v___x_376_ = l_Lean_mkNatLit(v_val_359_);
v___x_377_ = l_Lean_Expr_app___override(v___x_375_, v___x_376_);
v___x_378_ = lean_nat_mod(v_val_369_, v_val_359_);
lean_dec(v_val_359_);
lean_dec(v_val_369_);
v___x_379_ = l_Lean_Meta_mkNumeral(v___x_377_, v___x_378_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
if (lean_obj_tag(v___x_379_) == 0)
{
lean_object* v_a_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_390_; 
v_a_380_ = lean_ctor_get(v___x_379_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_379_);
if (v_isSharedCheck_390_ == 0)
{
v___x_382_ = v___x_379_;
v_isShared_383_ = v_isSharedCheck_390_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_a_380_);
lean_dec(v___x_379_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_390_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_385_; 
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v_a_380_);
v___x_385_ = v___x_371_;
goto v_reusejp_384_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_a_380_);
v___x_385_ = v_reuseFailAlloc_389_;
goto v_reusejp_384_;
}
v_reusejp_384_:
{
lean_object* v___x_387_; 
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 0, v___x_385_);
v___x_387_ = v___x_382_;
goto v_reusejp_386_;
}
else
{
lean_object* v_reuseFailAlloc_388_; 
v_reuseFailAlloc_388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_388_, 0, v___x_385_);
v___x_387_ = v_reuseFailAlloc_388_;
goto v_reusejp_386_;
}
v_reusejp_386_:
{
return v___x_387_;
}
}
}
}
else
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
lean_del_object(v___x_371_);
v_a_391_ = lean_ctor_get(v___x_379_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_379_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_379_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_379_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
}
else
{
lean_object* v___x_399_; lean_object* v___x_401_; 
lean_del_object(v___x_371_);
lean_dec(v_val_369_);
lean_dec(v_val_359_);
v___x_399_ = lean_box(0);
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 0, v___x_399_);
v___x_401_ = v___x_363_;
goto v_reusejp_400_;
}
else
{
lean_object* v_reuseFailAlloc_402_; 
v_reuseFailAlloc_402_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_402_, 0, v___x_399_);
v___x_401_ = v_reuseFailAlloc_402_;
goto v_reusejp_400_;
}
v_reusejp_400_:
{
return v___x_401_;
}
}
}
}
}
}
else
{
lean_object* v_a_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_412_; 
lean_dec(v_val_359_);
v_a_405_ = lean_ctor_get(v___x_360_, 0);
v_isSharedCheck_412_ = !lean_is_exclusive(v___x_360_);
if (v_isSharedCheck_412_ == 0)
{
v___x_407_ = v___x_360_;
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_a_405_);
lean_dec(v___x_360_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_412_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_410_; 
if (v_isShared_408_ == 0)
{
v___x_410_ = v___x_407_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_a_405_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
}
}
else
{
lean_object* v_a_414_; lean_object* v___x_416_; uint8_t v_isShared_417_; uint8_t v_isSharedCheck_421_; 
lean_dec_ref(v_arg_331_);
v_a_414_ = lean_ctor_get(v___x_350_, 0);
v_isSharedCheck_421_ = !lean_is_exclusive(v___x_350_);
if (v_isSharedCheck_421_ == 0)
{
v___x_416_ = v___x_350_;
v_isShared_417_ = v_isSharedCheck_421_;
goto v_resetjp_415_;
}
else
{
lean_inc(v_a_414_);
lean_dec(v___x_350_);
v___x_416_ = lean_box(0);
v_isShared_417_ = v_isSharedCheck_421_;
goto v_resetjp_415_;
}
v_resetjp_415_:
{
lean_object* v___x_419_; 
if (v_isShared_417_ == 0)
{
v___x_419_ = v___x_416_;
goto v_reusejp_418_;
}
else
{
lean_object* v_reuseFailAlloc_420_; 
v_reuseFailAlloc_420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_420_, 0, v_a_414_);
v___x_419_ = v_reuseFailAlloc_420_;
goto v_reusejp_418_;
}
v_reusejp_418_:
{
return v___x_419_;
}
}
}
}
}
else
{
lean_object* v___x_422_; 
lean_dec_ref(v___x_342_);
lean_dec_ref(v_arg_331_);
lean_dec_ref(v_e_315_);
lean_inc_ref(v_arg_341_);
v___x_422_ = l_Lean_Meta_getLitValueModulus_x3f(v_arg_341_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
if (lean_obj_tag(v___x_422_) == 0)
{
lean_object* v_a_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_484_; 
v_a_423_ = lean_ctor_get(v___x_422_, 0);
v_isSharedCheck_484_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_484_ == 0)
{
v___x_425_ = v___x_422_;
v_isShared_426_ = v_isSharedCheck_484_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_a_423_);
lean_dec(v___x_422_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_484_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
if (lean_obj_tag(v_a_423_) == 0)
{
lean_object* v___x_427_; lean_object* v___x_429_; 
lean_dec_ref(v_arg_341_);
lean_dec_ref(v_arg_336_);
v___x_427_ = lean_box(0);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 0, v___x_427_);
v___x_429_ = v___x_425_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v___x_427_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
else
{
lean_object* v_val_431_; lean_object* v___x_432_; 
v_val_431_ = lean_ctor_get(v_a_423_, 0);
lean_inc(v_val_431_);
lean_dec_ref_known(v_a_423_, 1);
v___x_432_ = l_Lean_Meta_getNatValue_x3f(v_arg_336_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec_ref(v_arg_336_);
if (lean_obj_tag(v___x_432_) == 0)
{
lean_object* v_a_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_475_; 
v_a_433_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_475_ == 0)
{
v___x_435_ = v___x_432_;
v_isShared_436_ = v_isSharedCheck_475_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_a_433_);
lean_dec(v___x_432_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_475_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
if (lean_obj_tag(v_a_433_) == 0)
{
lean_object* v___x_442_; lean_object* v___x_444_; 
lean_del_object(v___x_435_);
lean_dec(v_val_431_);
lean_dec_ref(v_arg_341_);
v___x_442_ = lean_box(0);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 0, v___x_442_);
v___x_444_ = v___x_425_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
else
{
lean_object* v_val_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_474_; 
lean_del_object(v___x_425_);
v_val_446_ = lean_ctor_get(v_a_433_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v_a_433_);
if (v_isSharedCheck_474_ == 0)
{
v___x_448_ = v_a_433_;
v_isShared_449_ = v_isSharedCheck_474_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_val_446_);
lean_dec(v_a_433_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_474_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; uint8_t v___x_451_; 
v___x_450_ = lean_unsigned_to_nat(0u);
v___x_451_ = lean_nat_dec_eq(v_val_431_, v___x_450_);
if (v___x_451_ == 0)
{
uint8_t v___x_452_; 
v___x_452_ = lean_nat_dec_lt(v_val_446_, v_val_431_);
if (v___x_452_ == 0)
{
lean_object* v___x_453_; lean_object* v___x_454_; 
lean_del_object(v___x_435_);
v___x_453_ = lean_nat_mod(v_val_446_, v_val_431_);
lean_dec(v_val_431_);
lean_dec(v_val_446_);
v___x_454_ = l_Lean_Meta_mkNumeral(v_arg_341_, v___x_453_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
if (lean_obj_tag(v___x_454_) == 0)
{
lean_object* v_a_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_465_; 
v_a_455_ = lean_ctor_get(v___x_454_, 0);
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_465_ == 0)
{
v___x_457_ = v___x_454_;
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_a_455_);
lean_dec(v___x_454_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_460_; 
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v_a_455_);
v___x_460_ = v___x_448_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_455_);
v___x_460_ = v_reuseFailAlloc_464_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
lean_object* v___x_462_; 
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 0, v___x_460_);
v___x_462_ = v___x_457_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_460_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
else
{
lean_object* v_a_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_473_; 
lean_del_object(v___x_448_);
v_a_466_ = lean_ctor_get(v___x_454_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_454_);
if (v_isSharedCheck_473_ == 0)
{
v___x_468_ = v___x_454_;
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_a_466_);
lean_dec(v___x_454_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_471_; 
if (v_isShared_469_ == 0)
{
v___x_471_ = v___x_468_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_a_466_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
else
{
lean_del_object(v___x_448_);
lean_dec(v_val_446_);
lean_dec(v_val_431_);
lean_dec_ref(v_arg_341_);
goto v___jp_437_;
}
}
else
{
lean_del_object(v___x_448_);
lean_dec(v_val_446_);
lean_dec(v_val_431_);
lean_dec_ref(v_arg_341_);
goto v___jp_437_;
}
}
}
v___jp_437_:
{
lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_438_ = lean_box(0);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 0, v___x_438_);
v___x_440_ = v___x_435_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_438_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
else
{
lean_object* v_a_476_; lean_object* v___x_478_; uint8_t v_isShared_479_; uint8_t v_isSharedCheck_483_; 
lean_dec(v_val_431_);
lean_del_object(v___x_425_);
lean_dec_ref(v_arg_341_);
v_a_476_ = lean_ctor_get(v___x_432_, 0);
v_isSharedCheck_483_ = !lean_is_exclusive(v___x_432_);
if (v_isSharedCheck_483_ == 0)
{
v___x_478_ = v___x_432_;
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
else
{
lean_inc(v_a_476_);
lean_dec(v___x_432_);
v___x_478_ = lean_box(0);
v_isShared_479_ = v_isSharedCheck_483_;
goto v_resetjp_477_;
}
v_resetjp_477_:
{
lean_object* v___x_481_; 
if (v_isShared_479_ == 0)
{
v___x_481_ = v___x_478_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_482_; 
v_reuseFailAlloc_482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_482_, 0, v_a_476_);
v___x_481_ = v_reuseFailAlloc_482_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
return v___x_481_;
}
}
}
}
}
}
else
{
lean_object* v_a_485_; lean_object* v___x_487_; uint8_t v_isShared_488_; uint8_t v_isSharedCheck_492_; 
lean_dec_ref(v_arg_341_);
lean_dec_ref(v_arg_336_);
v_a_485_ = lean_ctor_get(v___x_422_, 0);
v_isSharedCheck_492_ = !lean_is_exclusive(v___x_422_);
if (v_isSharedCheck_492_ == 0)
{
v___x_487_ = v___x_422_;
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
else
{
lean_inc(v_a_485_);
lean_dec(v___x_422_);
v___x_487_ = lean_box(0);
v_isShared_488_ = v_isSharedCheck_492_;
goto v_resetjp_486_;
}
v_resetjp_486_:
{
lean_object* v___x_490_; 
if (v_isShared_488_ == 0)
{
v___x_490_ = v___x_487_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_a_485_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
return v___x_490_;
}
}
}
}
}
}
else
{
lean_object* v___x_493_; 
lean_dec_ref(v___x_337_);
v___x_493_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm(v_e_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
if (lean_obj_tag(v___x_493_) == 0)
{
lean_object* v_a_494_; 
v_a_494_ = lean_ctor_get(v___x_493_, 0);
if (lean_obj_tag(v_a_494_) == 0)
{
lean_object* v___x_495_; 
lean_inc(v_a_494_);
lean_dec_ref_known(v___x_493_, 1);
v___x_495_ = l_Lean_Meta_getNatValue_x3f(v_arg_331_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec_ref(v_arg_331_);
if (lean_obj_tag(v___x_495_) == 0)
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_530_; 
v_a_496_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_530_ == 0)
{
v___x_498_ = v___x_495_;
v_isShared_499_ = v_isSharedCheck_530_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_530_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
if (lean_obj_tag(v_a_496_) == 0)
{
lean_object* v___x_501_; 
lean_dec_ref(v_arg_336_);
if (v_isShared_499_ == 0)
{
lean_ctor_set(v___x_498_, 0, v_a_494_);
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_494_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
else
{
lean_object* v_val_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_529_; 
lean_del_object(v___x_498_);
v_val_503_ = lean_ctor_get(v_a_496_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v_a_496_);
if (v_isSharedCheck_529_ == 0)
{
v___x_505_ = v_a_496_;
v_isShared_506_ = v_isSharedCheck_529_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_val_503_);
lean_dec(v_a_496_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_529_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_507_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normNumLit_x3f_bitVecOfNatForm___closed__2);
v___x_508_ = l_Lean_Expr_app___override(v___x_507_, v_arg_336_);
v___x_509_ = l_Lean_Meta_mkNumeral(v___x_508_, v_val_503_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
if (lean_obj_tag(v___x_509_) == 0)
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_520_; 
v_a_510_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_520_ == 0)
{
v___x_512_ = v___x_509_;
v_isShared_513_ = v_isSharedCheck_520_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_520_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 0, v_a_510_);
v___x_515_ = v___x_505_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_510_);
v___x_515_ = v_reuseFailAlloc_519_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
lean_object* v___x_517_; 
if (v_isShared_513_ == 0)
{
lean_ctor_set(v___x_512_, 0, v___x_515_);
v___x_517_ = v___x_512_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v___x_515_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
else
{
lean_object* v_a_521_; lean_object* v___x_523_; uint8_t v_isShared_524_; uint8_t v_isSharedCheck_528_; 
lean_del_object(v___x_505_);
v_a_521_ = lean_ctor_get(v___x_509_, 0);
v_isSharedCheck_528_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_528_ == 0)
{
v___x_523_ = v___x_509_;
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
else
{
lean_inc(v_a_521_);
lean_dec(v___x_509_);
v___x_523_ = lean_box(0);
v_isShared_524_ = v_isSharedCheck_528_;
goto v_resetjp_522_;
}
v_resetjp_522_:
{
lean_object* v___x_526_; 
if (v_isShared_524_ == 0)
{
v___x_526_ = v___x_523_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_527_; 
v_reuseFailAlloc_527_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_527_, 0, v_a_521_);
v___x_526_ = v_reuseFailAlloc_527_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
return v___x_526_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_531_; lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_538_; 
lean_dec_ref(v_arg_336_);
v_a_531_ = lean_ctor_get(v___x_495_, 0);
v_isSharedCheck_538_ = !lean_is_exclusive(v___x_495_);
if (v_isSharedCheck_538_ == 0)
{
v___x_533_ = v___x_495_;
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
else
{
lean_inc(v_a_531_);
lean_dec(v___x_495_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_538_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v___x_536_; 
if (v_isShared_534_ == 0)
{
v___x_536_ = v___x_533_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_537_; 
v_reuseFailAlloc_537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_537_, 0, v_a_531_);
v___x_536_ = v_reuseFailAlloc_537_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
return v___x_536_;
}
}
}
}
else
{
lean_dec_ref(v_arg_336_);
lean_dec_ref(v_arg_331_);
return v___x_493_;
}
}
else
{
lean_dec_ref(v_arg_336_);
lean_dec_ref(v_arg_331_);
return v___x_493_;
}
}
}
}
else
{
uint8_t v___x_539_; 
lean_dec_ref(v___x_332_);
v___x_539_ = l_Lean_Expr_isCharLit(v_e_315_);
lean_dec_ref(v_e_315_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; 
lean_del_object(v___x_327_);
v___x_540_ = l_Lean_Meta_getNatValue_x3f(v_arg_331_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
lean_dec_ref(v_arg_331_);
if (lean_obj_tag(v___x_540_) == 0)
{
lean_object* v_a_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_565_; 
v_a_541_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_565_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_565_ == 0)
{
v___x_543_ = v___x_540_;
v_isShared_544_ = v_isSharedCheck_565_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_a_541_);
lean_dec(v___x_540_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_565_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
if (lean_obj_tag(v_a_541_) == 0)
{
lean_object* v___x_545_; lean_object* v___x_547_; 
v___x_545_ = lean_box(0);
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_545_);
v___x_547_ = v___x_543_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_548_; 
v_reuseFailAlloc_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_548_, 0, v___x_545_);
v___x_547_ = v_reuseFailAlloc_548_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
return v___x_547_;
}
}
else
{
lean_object* v_val_549_; lean_object* v___x_551_; uint8_t v_isShared_552_; uint8_t v_isSharedCheck_564_; 
v_val_549_ = lean_ctor_get(v_a_541_, 0);
v_isSharedCheck_564_ = !lean_is_exclusive(v_a_541_);
if (v_isSharedCheck_564_ == 0)
{
v___x_551_ = v_a_541_;
v_isShared_552_ = v_isSharedCheck_564_;
goto v_resetjp_550_;
}
else
{
lean_inc(v_val_549_);
lean_dec(v_a_541_);
v___x_551_ = lean_box(0);
v_isShared_552_ = v_isSharedCheck_564_;
goto v_resetjp_550_;
}
v_resetjp_550_:
{
uint32_t v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_559_; 
v___x_553_ = l_Char_ofNat(v_val_549_);
lean_dec(v_val_549_);
v___x_554_ = lean_obj_once(&l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9, &l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9_once, _init_l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__9);
v___x_555_ = lean_uint32_to_nat(v___x_553_);
v___x_556_ = l_Lean_mkRawNatLit(v___x_555_);
v___x_557_ = l_Lean_Expr_app___override(v___x_554_, v___x_556_);
if (v_isShared_552_ == 0)
{
lean_ctor_set(v___x_551_, 0, v___x_557_);
v___x_559_ = v___x_551_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_563_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_561_; 
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 0, v___x_559_);
v___x_561_ = v___x_543_;
goto v_reusejp_560_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v___x_559_);
v___x_561_ = v_reuseFailAlloc_562_;
goto v_reusejp_560_;
}
v_reusejp_560_:
{
return v___x_561_;
}
}
}
}
}
}
else
{
lean_object* v_a_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_573_; 
v_a_566_ = lean_ctor_get(v___x_540_, 0);
v_isSharedCheck_573_ = !lean_is_exclusive(v___x_540_);
if (v_isSharedCheck_573_ == 0)
{
v___x_568_ = v___x_540_;
v_isShared_569_ = v_isSharedCheck_573_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_a_566_);
lean_dec(v___x_540_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_573_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
lean_object* v___x_571_; 
if (v_isShared_569_ == 0)
{
v___x_571_ = v___x_568_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_a_566_);
v___x_571_ = v_reuseFailAlloc_572_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
return v___x_571_;
}
}
}
}
else
{
lean_object* v___x_574_; lean_object* v___x_576_; 
lean_dec_ref(v_arg_331_);
v___x_574_ = lean_box(0);
if (v_isShared_328_ == 0)
{
lean_ctor_set(v___x_327_, 0, v___x_574_);
v___x_576_ = v___x_327_;
goto v_reusejp_575_;
}
else
{
lean_object* v_reuseFailAlloc_577_; 
v_reuseFailAlloc_577_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_577_, 0, v___x_574_);
v___x_576_ = v_reuseFailAlloc_577_;
goto v_reusejp_575_;
}
v_reusejp_575_:
{
return v___x_576_;
}
}
}
}
}
}
else
{
lean_object* v_a_579_; lean_object* v___x_581_; uint8_t v_isShared_582_; uint8_t v_isSharedCheck_586_; 
lean_dec_ref(v_e_315_);
v_a_579_ = lean_ctor_get(v___x_324_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_586_ == 0)
{
v___x_581_ = v___x_324_;
v_isShared_582_ = v_isSharedCheck_586_;
goto v_resetjp_580_;
}
else
{
lean_inc(v_a_579_);
lean_dec(v___x_324_);
v___x_581_ = lean_box(0);
v_isShared_582_ = v_isSharedCheck_586_;
goto v_resetjp_580_;
}
v_resetjp_580_:
{
lean_object* v___x_584_; 
if (v_isShared_582_ == 0)
{
v___x_584_ = v___x_581_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_a_579_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
v___jp_321_:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = lean_box(0);
v___x_323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_323_, 0, v___x_322_);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_normNumLit_x3f___boxed(lean_object* v_e_587_, lean_object* v_a_588_, lean_object* v_a_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_){
_start:
{
lean_object* v_res_593_; 
v_res_593_ = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_e_587_, v_a_588_, v_a_589_, v_a_590_, v_a_591_);
lean_dec(v_a_591_);
lean_dec_ref(v_a_590_);
lean_dec(v_a_589_);
lean_dec_ref(v_a_588_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(lean_object* v_e_596_, lean_object* v_k_597_, uint8_t v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_606_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__0));
v___x_607_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___closed__1));
if (v_a_598_ == 0)
{
lean_object* v___x_608_; lean_object* v_canon_609_; lean_object* v_cache_610_; lean_object* v___x_611_; 
v___x_608_ = lean_st_ref_get(v_a_600_);
v_canon_609_ = lean_ctor_get(v___x_608_, 11);
lean_inc_ref(v_canon_609_);
lean_dec(v___x_608_);
v_cache_610_ = lean_ctor_get(v_canon_609_, 0);
lean_inc_ref(v_cache_610_);
lean_dec_ref(v_canon_609_);
lean_inc_ref(v_e_596_);
v___x_611_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_606_, v___x_607_, v_cache_610_, v_e_596_);
lean_dec_ref(v_cache_610_);
if (lean_obj_tag(v___x_611_) == 0)
{
lean_object* v___x_612_; lean_object* v___x_613_; 
v___x_612_ = lean_box(v_a_598_);
lean_inc(v_a_604_);
lean_inc_ref(v_a_603_);
lean_inc(v_a_602_);
lean_inc_ref(v_a_601_);
lean_inc(v_a_600_);
lean_inc_ref(v_a_599_);
v___x_613_ = lean_apply_8(v_k_597_, v___x_612_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_, lean_box(0));
if (lean_obj_tag(v___x_613_) == 0)
{
lean_object* v_a_614_; lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_654_; 
v_a_614_ = lean_ctor_get(v___x_613_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_613_);
if (v_isSharedCheck_654_ == 0)
{
v___x_616_ = v___x_613_;
v_isShared_617_ = v_isSharedCheck_654_;
goto v_resetjp_615_;
}
else
{
lean_inc(v_a_614_);
lean_dec(v___x_613_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_654_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; lean_object* v_canon_619_; lean_object* v_share_620_; lean_object* v_maxFVar_621_; lean_object* v_proofInstInfo_622_; lean_object* v_proofInstInfoFVar_623_; lean_object* v_letValue_624_; lean_object* v_inferType_625_; lean_object* v_getLevel_626_; lean_object* v_congrInfo_627_; lean_object* v_defEqI_628_; lean_object* v_extensions_629_; lean_object* v_issues_630_; lean_object* v_instanceOverrides_631_; uint8_t v_debug_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_653_; 
v___x_618_ = lean_st_ref_take(v_a_600_);
v_canon_619_ = lean_ctor_get(v___x_618_, 11);
v_share_620_ = lean_ctor_get(v___x_618_, 0);
v_maxFVar_621_ = lean_ctor_get(v___x_618_, 1);
v_proofInstInfo_622_ = lean_ctor_get(v___x_618_, 2);
v_proofInstInfoFVar_623_ = lean_ctor_get(v___x_618_, 3);
v_letValue_624_ = lean_ctor_get(v___x_618_, 4);
v_inferType_625_ = lean_ctor_get(v___x_618_, 5);
v_getLevel_626_ = lean_ctor_get(v___x_618_, 6);
v_congrInfo_627_ = lean_ctor_get(v___x_618_, 7);
v_defEqI_628_ = lean_ctor_get(v___x_618_, 8);
v_extensions_629_ = lean_ctor_get(v___x_618_, 9);
v_issues_630_ = lean_ctor_get(v___x_618_, 10);
v_instanceOverrides_631_ = lean_ctor_get(v___x_618_, 12);
v_debug_632_ = lean_ctor_get_uint8(v___x_618_, sizeof(void*)*13);
v_isSharedCheck_653_ = !lean_is_exclusive(v___x_618_);
if (v_isSharedCheck_653_ == 0)
{
v___x_634_ = v___x_618_;
v_isShared_635_ = v_isSharedCheck_653_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_instanceOverrides_631_);
lean_inc(v_canon_619_);
lean_inc(v_issues_630_);
lean_inc(v_extensions_629_);
lean_inc(v_defEqI_628_);
lean_inc(v_congrInfo_627_);
lean_inc(v_getLevel_626_);
lean_inc(v_inferType_625_);
lean_inc(v_letValue_624_);
lean_inc(v_proofInstInfoFVar_623_);
lean_inc(v_proofInstInfo_622_);
lean_inc(v_maxFVar_621_);
lean_inc(v_share_620_);
lean_dec(v___x_618_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_653_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v_cache_636_; lean_object* v_cacheInType_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_652_; 
v_cache_636_ = lean_ctor_get(v_canon_619_, 0);
v_cacheInType_637_ = lean_ctor_get(v_canon_619_, 1);
v_isSharedCheck_652_ = !lean_is_exclusive(v_canon_619_);
if (v_isSharedCheck_652_ == 0)
{
v___x_639_ = v_canon_619_;
v_isShared_640_ = v_isSharedCheck_652_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_cacheInType_637_);
lean_inc(v_cache_636_);
lean_dec(v_canon_619_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_652_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_643_; 
lean_inc(v_a_614_);
v___x_641_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_606_, v___x_607_, v_cache_636_, v_e_596_, v_a_614_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_651_; 
v_reuseFailAlloc_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_651_, 0, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_651_, 1, v_cacheInType_637_);
v___x_643_ = v_reuseFailAlloc_651_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
lean_object* v___x_645_; 
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 11, v___x_643_);
v___x_645_ = v___x_634_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v_share_620_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v_maxFVar_621_);
lean_ctor_set(v_reuseFailAlloc_650_, 2, v_proofInstInfo_622_);
lean_ctor_set(v_reuseFailAlloc_650_, 3, v_proofInstInfoFVar_623_);
lean_ctor_set(v_reuseFailAlloc_650_, 4, v_letValue_624_);
lean_ctor_set(v_reuseFailAlloc_650_, 5, v_inferType_625_);
lean_ctor_set(v_reuseFailAlloc_650_, 6, v_getLevel_626_);
lean_ctor_set(v_reuseFailAlloc_650_, 7, v_congrInfo_627_);
lean_ctor_set(v_reuseFailAlloc_650_, 8, v_defEqI_628_);
lean_ctor_set(v_reuseFailAlloc_650_, 9, v_extensions_629_);
lean_ctor_set(v_reuseFailAlloc_650_, 10, v_issues_630_);
lean_ctor_set(v_reuseFailAlloc_650_, 11, v___x_643_);
lean_ctor_set(v_reuseFailAlloc_650_, 12, v_instanceOverrides_631_);
lean_ctor_set_uint8(v_reuseFailAlloc_650_, sizeof(void*)*13, v_debug_632_);
v___x_645_ = v_reuseFailAlloc_650_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
lean_object* v___x_646_; lean_object* v___x_648_; 
v___x_646_ = lean_st_ref_put(v_a_600_, v___x_645_);
if (v_isShared_617_ == 0)
{
v___x_648_ = v___x_616_;
goto v_reusejp_647_;
}
else
{
lean_object* v_reuseFailAlloc_649_; 
v_reuseFailAlloc_649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_649_, 0, v_a_614_);
v___x_648_ = v_reuseFailAlloc_649_;
goto v_reusejp_647_;
}
v_reusejp_647_:
{
return v___x_648_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_596_);
return v___x_613_;
}
}
else
{
lean_object* v_val_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec_ref(v_k_597_);
lean_dec_ref(v_e_596_);
v_val_655_ = lean_ctor_get(v___x_611_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_611_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_val_655_);
lean_dec(v___x_611_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
lean_ctor_set_tag(v___x_657_, 0);
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_val_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
else
{
lean_object* v___x_663_; lean_object* v_canon_664_; lean_object* v_cacheInType_665_; lean_object* v___x_666_; 
v___x_663_ = lean_st_ref_get(v_a_600_);
v_canon_664_ = lean_ctor_get(v___x_663_, 11);
lean_inc_ref(v_canon_664_);
lean_dec(v___x_663_);
v_cacheInType_665_ = lean_ctor_get(v_canon_664_, 1);
lean_inc_ref(v_cacheInType_665_);
lean_dec_ref(v_canon_664_);
lean_inc_ref(v_e_596_);
v___x_666_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_606_, v___x_607_, v_cacheInType_665_, v_e_596_);
lean_dec_ref(v_cacheInType_665_);
if (lean_obj_tag(v___x_666_) == 0)
{
lean_object* v___x_667_; lean_object* v___x_668_; 
v___x_667_ = lean_box(v_a_598_);
lean_inc(v_a_604_);
lean_inc_ref(v_a_603_);
lean_inc(v_a_602_);
lean_inc_ref(v_a_601_);
lean_inc(v_a_600_);
lean_inc_ref(v_a_599_);
v___x_668_ = lean_apply_8(v_k_597_, v___x_667_, v_a_599_, v_a_600_, v_a_601_, v_a_602_, v_a_603_, v_a_604_, lean_box(0));
if (lean_obj_tag(v___x_668_) == 0)
{
lean_object* v_a_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_709_; 
v_a_669_ = lean_ctor_get(v___x_668_, 0);
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_668_);
if (v_isSharedCheck_709_ == 0)
{
v___x_671_ = v___x_668_;
v_isShared_672_ = v_isSharedCheck_709_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_a_669_);
lean_dec(v___x_668_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_709_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_673_; lean_object* v_canon_674_; lean_object* v_share_675_; lean_object* v_maxFVar_676_; lean_object* v_proofInstInfo_677_; lean_object* v_proofInstInfoFVar_678_; lean_object* v_letValue_679_; lean_object* v_inferType_680_; lean_object* v_getLevel_681_; lean_object* v_congrInfo_682_; lean_object* v_defEqI_683_; lean_object* v_extensions_684_; lean_object* v_issues_685_; lean_object* v_instanceOverrides_686_; uint8_t v_debug_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_708_; 
v___x_673_ = lean_st_ref_take(v_a_600_);
v_canon_674_ = lean_ctor_get(v___x_673_, 11);
v_share_675_ = lean_ctor_get(v___x_673_, 0);
v_maxFVar_676_ = lean_ctor_get(v___x_673_, 1);
v_proofInstInfo_677_ = lean_ctor_get(v___x_673_, 2);
v_proofInstInfoFVar_678_ = lean_ctor_get(v___x_673_, 3);
v_letValue_679_ = lean_ctor_get(v___x_673_, 4);
v_inferType_680_ = lean_ctor_get(v___x_673_, 5);
v_getLevel_681_ = lean_ctor_get(v___x_673_, 6);
v_congrInfo_682_ = lean_ctor_get(v___x_673_, 7);
v_defEqI_683_ = lean_ctor_get(v___x_673_, 8);
v_extensions_684_ = lean_ctor_get(v___x_673_, 9);
v_issues_685_ = lean_ctor_get(v___x_673_, 10);
v_instanceOverrides_686_ = lean_ctor_get(v___x_673_, 12);
v_debug_687_ = lean_ctor_get_uint8(v___x_673_, sizeof(void*)*13);
v_isSharedCheck_708_ = !lean_is_exclusive(v___x_673_);
if (v_isSharedCheck_708_ == 0)
{
v___x_689_ = v___x_673_;
v_isShared_690_ = v_isSharedCheck_708_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_instanceOverrides_686_);
lean_inc(v_canon_674_);
lean_inc(v_issues_685_);
lean_inc(v_extensions_684_);
lean_inc(v_defEqI_683_);
lean_inc(v_congrInfo_682_);
lean_inc(v_getLevel_681_);
lean_inc(v_inferType_680_);
lean_inc(v_letValue_679_);
lean_inc(v_proofInstInfoFVar_678_);
lean_inc(v_proofInstInfo_677_);
lean_inc(v_maxFVar_676_);
lean_inc(v_share_675_);
lean_dec(v___x_673_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_708_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v_cache_691_; lean_object* v_cacheInType_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_707_; 
v_cache_691_ = lean_ctor_get(v_canon_674_, 0);
v_cacheInType_692_ = lean_ctor_get(v_canon_674_, 1);
v_isSharedCheck_707_ = !lean_is_exclusive(v_canon_674_);
if (v_isSharedCheck_707_ == 0)
{
v___x_694_ = v_canon_674_;
v_isShared_695_ = v_isSharedCheck_707_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_cacheInType_692_);
lean_inc(v_cache_691_);
lean_dec(v_canon_674_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_707_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_698_; 
lean_inc(v_a_669_);
v___x_696_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_606_, v___x_607_, v_cacheInType_692_, v_e_596_, v_a_669_);
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 1, v___x_696_);
v___x_698_ = v___x_694_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_cache_691_);
lean_ctor_set(v_reuseFailAlloc_706_, 1, v___x_696_);
v___x_698_ = v_reuseFailAlloc_706_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_700_; 
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 11, v___x_698_);
v___x_700_ = v___x_689_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_share_675_);
lean_ctor_set(v_reuseFailAlloc_705_, 1, v_maxFVar_676_);
lean_ctor_set(v_reuseFailAlloc_705_, 2, v_proofInstInfo_677_);
lean_ctor_set(v_reuseFailAlloc_705_, 3, v_proofInstInfoFVar_678_);
lean_ctor_set(v_reuseFailAlloc_705_, 4, v_letValue_679_);
lean_ctor_set(v_reuseFailAlloc_705_, 5, v_inferType_680_);
lean_ctor_set(v_reuseFailAlloc_705_, 6, v_getLevel_681_);
lean_ctor_set(v_reuseFailAlloc_705_, 7, v_congrInfo_682_);
lean_ctor_set(v_reuseFailAlloc_705_, 8, v_defEqI_683_);
lean_ctor_set(v_reuseFailAlloc_705_, 9, v_extensions_684_);
lean_ctor_set(v_reuseFailAlloc_705_, 10, v_issues_685_);
lean_ctor_set(v_reuseFailAlloc_705_, 11, v___x_698_);
lean_ctor_set(v_reuseFailAlloc_705_, 12, v_instanceOverrides_686_);
lean_ctor_set_uint8(v_reuseFailAlloc_705_, sizeof(void*)*13, v_debug_687_);
v___x_700_ = v_reuseFailAlloc_705_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_701_ = lean_st_ref_put(v_a_600_, v___x_700_);
if (v_isShared_672_ == 0)
{
v___x_703_ = v___x_671_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_a_669_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_596_);
return v___x_668_;
}
}
else
{
lean_object* v_val_710_; lean_object* v___x_712_; uint8_t v_isShared_713_; uint8_t v_isSharedCheck_717_; 
lean_dec_ref(v_k_597_);
lean_dec_ref(v_e_596_);
v_val_710_ = lean_ctor_get(v___x_666_, 0);
v_isSharedCheck_717_ = !lean_is_exclusive(v___x_666_);
if (v_isSharedCheck_717_ == 0)
{
v___x_712_ = v___x_666_;
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
else
{
lean_inc(v_val_710_);
lean_dec(v___x_666_);
v___x_712_ = lean_box(0);
v_isShared_713_ = v_isSharedCheck_717_;
goto v_resetjp_711_;
}
v_resetjp_711_:
{
lean_object* v___x_715_; 
if (v_isShared_713_ == 0)
{
lean_ctor_set_tag(v___x_712_, 0);
v___x_715_ = v___x_712_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_716_; 
v_reuseFailAlloc_716_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_716_, 0, v_val_710_);
v___x_715_ = v_reuseFailAlloc_716_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
return v___x_715_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching___boxed(lean_object* v_e_718_, lean_object* v_k_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
uint8_t v_a_boxed_728_; lean_object* v_res_729_; 
v_a_boxed_728_ = lean_unbox(v_a_720_);
v_res_729_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_withCaching(v_e_718_, v_k_719_, v_a_boxed_728_, v_a_721_, v_a_722_, v_a_723_, v_a_724_, v_a_725_, v_a_726_);
lean_dec(v_a_726_);
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec_ref(v_a_723_);
lean_dec(v_a_722_);
lean_dec_ref(v_a_721_);
return v_res_729_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(lean_object* v_e_736_){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v___x_737_ = l_Lean_Expr_cleanupAnnotations(v_e_736_);
v___x_738_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__1));
v___x_739_ = l_Lean_Expr_isConstOf(v___x_737_, v___x_738_);
if (v___x_739_ == 0)
{
uint8_t v___x_740_; 
v___x_740_ = l_Lean_Expr_isApp(v___x_737_);
if (v___x_740_ == 0)
{
lean_dec_ref(v___x_737_);
return v___x_740_;
}
else
{
lean_object* v___x_741_; uint8_t v___x_742_; 
v___x_741_ = l_Lean_Expr_appFnCleanup___redArg(v___x_737_);
v___x_742_ = l_Lean_Expr_isApp(v___x_741_);
if (v___x_742_ == 0)
{
lean_dec_ref(v___x_741_);
lean_dec_ref(v___x_737_);
return v___x_742_;
}
else
{
lean_object* v___x_743_; uint8_t v___x_744_; 
v___x_743_ = l_Lean_Expr_appFnCleanup___redArg(v___x_741_);
v___x_744_ = l_Lean_Expr_isApp(v___x_743_);
if (v___x_744_ == 0)
{
lean_dec_ref(v___x_743_);
lean_dec_ref(v___x_741_);
lean_dec_ref(v___x_737_);
return v___x_744_;
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v___x_745_ = l_Lean_Expr_appFnCleanup___redArg(v___x_743_);
lean_dec_ref(v___x_743_);
v___x_746_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3));
v___x_747_ = l_Lean_Expr_isConstOf(v___x_745_, v___x_746_);
lean_dec_ref(v___x_745_);
if (v___x_747_ == 0)
{
lean_dec_ref(v___x_741_);
lean_dec_ref(v___x_737_);
return v___x_747_;
}
else
{
lean_object* v_arg_748_; uint8_t v___x_749_; 
v_arg_748_ = lean_ctor_get(v___x_741_, 1);
lean_inc_ref(v_arg_748_);
lean_dec_ref(v___x_741_);
v___x_749_ = l_Lean_Expr_isBoolTrue(v_arg_748_);
lean_dec_ref(v_arg_748_);
if (v___x_749_ == 0)
{
lean_dec_ref(v___x_737_);
return v___x_749_;
}
else
{
lean_object* v_arg_750_; uint8_t v___x_751_; 
v_arg_750_ = lean_ctor_get(v___x_737_, 1);
lean_inc_ref(v_arg_750_);
lean_dec_ref(v___x_737_);
v___x_751_ = l_Lean_Expr_isBoolTrue(v_arg_750_);
lean_dec_ref(v_arg_750_);
return v___x_751_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_737_);
return v___x_739_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___boxed(lean_object* v_e_752_){
_start:
{
uint8_t v_res_753_; lean_object* v_r_754_; 
v_res_753_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(v_e_752_);
lean_dec_ref(v_e_752_);
v_r_754_ = lean_box(v_res_753_);
return v_r_754_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(lean_object* v_e_758_){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; uint8_t v___x_761_; 
v___x_759_ = l_Lean_Expr_cleanupAnnotations(v_e_758_);
v___x_760_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___closed__1));
v___x_761_ = l_Lean_Expr_isConstOf(v___x_759_, v___x_760_);
if (v___x_761_ == 0)
{
uint8_t v___x_762_; 
v___x_762_ = l_Lean_Expr_isApp(v___x_759_);
if (v___x_762_ == 0)
{
lean_dec_ref(v___x_759_);
return v___x_762_;
}
else
{
lean_object* v___x_763_; uint8_t v___x_764_; 
v___x_763_ = l_Lean_Expr_appFnCleanup___redArg(v___x_759_);
v___x_764_ = l_Lean_Expr_isApp(v___x_763_);
if (v___x_764_ == 0)
{
lean_dec_ref(v___x_763_);
lean_dec_ref(v___x_759_);
return v___x_764_;
}
else
{
lean_object* v___x_765_; uint8_t v___x_766_; 
v___x_765_ = l_Lean_Expr_appFnCleanup___redArg(v___x_763_);
v___x_766_ = l_Lean_Expr_isApp(v___x_765_);
if (v___x_766_ == 0)
{
lean_dec_ref(v___x_765_);
lean_dec_ref(v___x_763_);
lean_dec_ref(v___x_759_);
return v___x_766_;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v___x_767_ = l_Lean_Expr_appFnCleanup___redArg(v___x_765_);
lean_dec_ref(v___x_765_);
v___x_768_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond___closed__3));
v___x_769_ = l_Lean_Expr_isConstOf(v___x_767_, v___x_768_);
lean_dec_ref(v___x_767_);
if (v___x_769_ == 0)
{
lean_dec_ref(v___x_763_);
lean_dec_ref(v___x_759_);
return v___x_769_;
}
else
{
lean_object* v_arg_770_; uint8_t v___x_771_; 
v_arg_770_ = lean_ctor_get(v___x_763_, 1);
lean_inc_ref(v_arg_770_);
lean_dec_ref(v___x_763_);
v___x_771_ = l_Lean_Expr_isBoolFalse(v_arg_770_);
lean_dec_ref(v_arg_770_);
if (v___x_771_ == 0)
{
lean_dec_ref(v___x_759_);
return v___x_771_;
}
else
{
lean_object* v_arg_772_; uint8_t v___x_773_; 
v_arg_772_ = lean_ctor_get(v___x_759_, 1);
lean_inc_ref(v_arg_772_);
lean_dec_ref(v___x_759_);
v___x_773_ = l_Lean_Expr_isBoolTrue(v_arg_772_);
lean_dec_ref(v_arg_772_);
return v___x_773_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_759_);
return v___x_761_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond___boxed(lean_object* v_e_774_){
_start:
{
uint8_t v_res_775_; lean_object* v_r_776_; 
v_res_775_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(v_e_774_);
lean_dec_ref(v_e_774_);
v_r_776_ = lean_box(v_res_775_);
return v_r_776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl(uint8_t v_x_777_){
_start:
{
lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_778_ = lean_box(v_x_777_);
v___x_779_ = lean_obj_tag_nat(v___x_778_);
lean_dec(v___x_778_);
return v___x_779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl___boxed(lean_object* v_x_780_){
_start:
{
uint8_t v_x_4__boxed_781_; lean_object* v_res_782_; 
v_x_4__boxed_781_ = lean_unbox(v_x_780_);
v_res_782_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorIdx___impl(v_x_4__boxed_781_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg(lean_object* v_k_783_){
_start:
{
lean_inc(v_k_783_);
return v_k_783_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg___boxed(lean_object* v_k_784_){
_start:
{
lean_object* v_res_785_; 
v_res_785_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___redArg(v_k_784_);
lean_dec(v_k_784_);
return v_res_785_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim(lean_object* v_motive_786_, lean_object* v_ctorIdx_787_, uint8_t v_t_788_, lean_object* v_h_789_, lean_object* v_k_790_){
_start:
{
lean_inc(v_k_790_);
return v_k_790_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim___boxed(lean_object* v_motive_791_, lean_object* v_ctorIdx_792_, lean_object* v_t_793_, lean_object* v_h_794_, lean_object* v_k_795_){
_start:
{
uint8_t v_t_boxed_796_; lean_object* v_res_797_; 
v_t_boxed_796_ = lean_unbox(v_t_793_);
v_res_797_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_ctorElim(v_motive_791_, v_ctorIdx_792_, v_t_boxed_796_, v_h_794_, v_k_795_);
lean_dec(v_k_795_);
lean_dec(v_ctorIdx_792_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg(lean_object* v_canonType_798_){
_start:
{
lean_inc(v_canonType_798_);
return v_canonType_798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg___boxed(lean_object* v_canonType_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___redArg(v_canonType_799_);
lean_dec(v_canonType_799_);
return v_res_800_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim(lean_object* v_motive_801_, uint8_t v_t_802_, lean_object* v_h_803_, lean_object* v_canonType_804_){
_start:
{
lean_inc(v_canonType_804_);
return v_canonType_804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim___boxed(lean_object* v_motive_805_, lean_object* v_t_806_, lean_object* v_h_807_, lean_object* v_canonType_808_){
_start:
{
uint8_t v_t_boxed_809_; lean_object* v_res_810_; 
v_t_boxed_809_ = lean_unbox(v_t_806_);
v_res_810_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonType_elim(v_motive_805_, v_t_boxed_809_, v_h_807_, v_canonType_808_);
lean_dec(v_canonType_808_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg(lean_object* v_canonInst_811_){
_start:
{
lean_inc(v_canonInst_811_);
return v_canonInst_811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg___boxed(lean_object* v_canonInst_812_){
_start:
{
lean_object* v_res_813_; 
v_res_813_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___redArg(v_canonInst_812_);
lean_dec(v_canonInst_812_);
return v_res_813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim(lean_object* v_motive_814_, uint8_t v_t_815_, lean_object* v_h_816_, lean_object* v_canonInst_817_){
_start:
{
lean_inc(v_canonInst_817_);
return v_canonInst_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim___boxed(lean_object* v_motive_818_, lean_object* v_t_819_, lean_object* v_h_820_, lean_object* v_canonInst_821_){
_start:
{
uint8_t v_t_boxed_822_; lean_object* v_res_823_; 
v_t_boxed_822_ = lean_unbox(v_t_819_);
v_res_823_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonInst_elim(v_motive_818_, v_t_boxed_822_, v_h_820_, v_canonInst_821_);
lean_dec(v_canonInst_821_);
return v_res_823_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg(lean_object* v_canonImplicit_824_){
_start:
{
lean_inc(v_canonImplicit_824_);
return v_canonImplicit_824_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg___boxed(lean_object* v_canonImplicit_825_){
_start:
{
lean_object* v_res_826_; 
v_res_826_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___redArg(v_canonImplicit_825_);
lean_dec(v_canonImplicit_825_);
return v_res_826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim(lean_object* v_motive_827_, uint8_t v_t_828_, lean_object* v_h_829_, lean_object* v_canonImplicit_830_){
_start:
{
lean_inc(v_canonImplicit_830_);
return v_canonImplicit_830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim___boxed(lean_object* v_motive_831_, lean_object* v_t_832_, lean_object* v_h_833_, lean_object* v_canonImplicit_834_){
_start:
{
uint8_t v_t_boxed_835_; lean_object* v_res_836_; 
v_t_boxed_835_ = lean_unbox(v_t_832_);
v_res_836_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_canonImplicit_elim(v_motive_831_, v_t_boxed_835_, v_h_833_, v_canonImplicit_834_);
lean_dec(v_canonImplicit_834_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg(lean_object* v_visit_837_){
_start:
{
lean_inc(v_visit_837_);
return v_visit_837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg___boxed(lean_object* v_visit_838_){
_start:
{
lean_object* v_res_839_; 
v_res_839_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___redArg(v_visit_838_);
lean_dec(v_visit_838_);
return v_res_839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim(lean_object* v_motive_840_, uint8_t v_t_841_, lean_object* v_h_842_, lean_object* v_visit_843_){
_start:
{
lean_inc(v_visit_843_);
return v_visit_843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim___boxed(lean_object* v_motive_844_, lean_object* v_t_845_, lean_object* v_h_846_, lean_object* v_visit_847_){
_start:
{
uint8_t v_t_boxed_848_; lean_object* v_res_849_; 
v_t_boxed_848_ = lean_unbox(v_t_845_);
v_res_849_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_ShouldCanonResult_visit_elim(v_motive_844_, v_t_boxed_848_, v_h_846_, v_visit_847_);
lean_dec(v_visit_847_);
return v_res_849_;
}
}
static uint8_t _init_l_Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult_default(void){
_start:
{
uint8_t v___x_850_; 
v___x_850_ = 0;
return v___x_850_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instInhabitedShouldCanonResult(void){
_start:
{
uint8_t v___x_851_; 
v___x_851_ = 0;
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0(uint8_t v_r_864_, lean_object* v_x_865_){
_start:
{
switch(v_r_864_)
{
case 0:
{
lean_object* v___x_866_; 
v___x_866_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1));
return v___x_866_;
}
case 1:
{
lean_object* v___x_867_; 
v___x_867_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3));
return v___x_867_;
}
case 2:
{
lean_object* v___x_868_; 
v___x_868_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5));
return v___x_868_;
}
default: 
{
lean_object* v___x_869_; 
v___x_869_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7));
return v___x_869_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___boxed(lean_object* v_r_870_, lean_object* v_x_871_){
_start:
{
uint8_t v_r_boxed_872_; lean_object* v_res_873_; 
v_r_boxed_872_ = lean_unbox(v_r_870_);
v_res_873_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0(v_r_boxed_872_, v_x_871_);
lean_dec(v_x_871_);
return v_res_873_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(lean_object* v_pinfos_876_, lean_object* v_i_877_, lean_object* v_arg_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_934_ = lean_array_get_size(v_pinfos_876_);
v___x_935_ = lean_nat_dec_lt(v_i_877_, v___x_934_);
if (v___x_935_ == 0)
{
v___y_885_ = v_a_879_;
v___y_886_ = v_a_880_;
v___y_887_ = v_a_881_;
v___y_888_ = v_a_882_;
goto v___jp_884_;
}
else
{
lean_object* v_pinfo_936_; uint8_t v_isInstance_937_; 
v_pinfo_936_ = lean_array_fget_borrowed(v_pinfos_876_, v_i_877_);
v_isInstance_937_ = lean_ctor_get_uint8(v_pinfo_936_, sizeof(void*)*1 + 4);
if (v_isInstance_937_ == 0)
{
uint8_t v_isProp_938_; 
v_isProp_938_ = lean_ctor_get_uint8(v_pinfo_936_, sizeof(void*)*1 + 2);
if (v_isProp_938_ == 0)
{
uint8_t v___x_939_; 
v___x_939_ = l_Lean_Meta_ParamInfo_isImplicit(v_pinfo_936_);
if (v___x_939_ == 0)
{
v___y_885_ = v_a_879_;
v___y_886_ = v_a_880_;
v___y_887_ = v_a_881_;
v___y_888_ = v_a_882_;
goto v___jp_884_;
}
else
{
lean_object* v___x_940_; 
v___x_940_ = l_Lean_Meta_isTypeFormer(v_arg_878_, v_a_879_, v_a_880_, v_a_881_, v_a_882_);
if (lean_obj_tag(v___x_940_) == 0)
{
lean_object* v_a_941_; lean_object* v___x_943_; uint8_t v_isShared_944_; uint8_t v_isSharedCheck_956_; 
v_a_941_ = lean_ctor_get(v___x_940_, 0);
v_isSharedCheck_956_ = !lean_is_exclusive(v___x_940_);
if (v_isSharedCheck_956_ == 0)
{
v___x_943_ = v___x_940_;
v_isShared_944_ = v_isSharedCheck_956_;
goto v_resetjp_942_;
}
else
{
lean_inc(v_a_941_);
lean_dec(v___x_940_);
v___x_943_ = lean_box(0);
v_isShared_944_ = v_isSharedCheck_956_;
goto v_resetjp_942_;
}
v_resetjp_942_:
{
uint8_t v___x_945_; 
v___x_945_ = lean_unbox(v_a_941_);
lean_dec(v_a_941_);
if (v___x_945_ == 0)
{
uint8_t v___x_946_; lean_object* v___x_947_; lean_object* v___x_949_; 
v___x_946_ = 2;
v___x_947_ = lean_box(v___x_946_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 0, v___x_947_);
v___x_949_ = v___x_943_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_947_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
return v___x_949_;
}
}
else
{
uint8_t v___x_951_; lean_object* v___x_952_; lean_object* v___x_954_; 
v___x_951_ = 0;
v___x_952_ = lean_box(v___x_951_);
if (v_isShared_944_ == 0)
{
lean_ctor_set(v___x_943_, 0, v___x_952_);
v___x_954_ = v___x_943_;
goto v_reusejp_953_;
}
else
{
lean_object* v_reuseFailAlloc_955_; 
v_reuseFailAlloc_955_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_955_, 0, v___x_952_);
v___x_954_ = v_reuseFailAlloc_955_;
goto v_reusejp_953_;
}
v_reusejp_953_:
{
return v___x_954_;
}
}
}
}
else
{
lean_object* v_a_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_964_; 
v_a_957_ = lean_ctor_get(v___x_940_, 0);
v_isSharedCheck_964_ = !lean_is_exclusive(v___x_940_);
if (v_isSharedCheck_964_ == 0)
{
v___x_959_ = v___x_940_;
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_a_957_);
lean_dec(v___x_940_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_964_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
lean_object* v___x_962_; 
if (v_isShared_960_ == 0)
{
v___x_962_ = v___x_959_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_963_; 
v_reuseFailAlloc_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_963_, 0, v_a_957_);
v___x_962_ = v_reuseFailAlloc_963_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
return v___x_962_;
}
}
}
}
}
else
{
uint8_t v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
lean_dec_ref(v_arg_878_);
v___x_965_ = 3;
v___x_966_ = lean_box(v___x_965_);
v___x_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_967_, 0, v___x_966_);
return v___x_967_;
}
}
else
{
uint8_t v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
lean_dec_ref(v_arg_878_);
v___x_968_ = 1;
v___x_969_ = lean_box(v___x_968_);
v___x_970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_970_, 0, v___x_969_);
return v___x_970_;
}
}
v___jp_884_:
{
lean_object* v___x_889_; 
lean_inc_ref(v_arg_878_);
v___x_889_ = l_Lean_Meta_isProp(v_arg_878_, v___y_885_, v___y_886_, v___y_887_, v___y_888_);
if (lean_obj_tag(v___x_889_) == 0)
{
lean_object* v_a_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_925_; 
v_a_890_ = lean_ctor_get(v___x_889_, 0);
v_isSharedCheck_925_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_925_ == 0)
{
v___x_892_ = v___x_889_;
v_isShared_893_ = v_isSharedCheck_925_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_a_890_);
lean_dec(v___x_889_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_925_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
uint8_t v___x_894_; 
v___x_894_ = lean_unbox(v_a_890_);
lean_dec(v_a_890_);
if (v___x_894_ == 0)
{
lean_object* v___x_895_; 
lean_del_object(v___x_892_);
v___x_895_ = l_Lean_Meta_isTypeFormer(v_arg_878_, v___y_885_, v___y_886_, v___y_887_, v___y_888_);
if (lean_obj_tag(v___x_895_) == 0)
{
lean_object* v_a_896_; lean_object* v___x_898_; uint8_t v_isShared_899_; uint8_t v_isSharedCheck_911_; 
v_a_896_ = lean_ctor_get(v___x_895_, 0);
v_isSharedCheck_911_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_911_ == 0)
{
v___x_898_ = v___x_895_;
v_isShared_899_ = v_isSharedCheck_911_;
goto v_resetjp_897_;
}
else
{
lean_inc(v_a_896_);
lean_dec(v___x_895_);
v___x_898_ = lean_box(0);
v_isShared_899_ = v_isSharedCheck_911_;
goto v_resetjp_897_;
}
v_resetjp_897_:
{
uint8_t v___x_900_; 
v___x_900_ = lean_unbox(v_a_896_);
lean_dec(v_a_896_);
if (v___x_900_ == 0)
{
uint8_t v___x_901_; lean_object* v___x_902_; lean_object* v___x_904_; 
v___x_901_ = 3;
v___x_902_ = lean_box(v___x_901_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 0, v___x_902_);
v___x_904_ = v___x_898_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_902_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
else
{
uint8_t v___x_906_; lean_object* v___x_907_; lean_object* v___x_909_; 
v___x_906_ = 0;
v___x_907_ = lean_box(v___x_906_);
if (v_isShared_899_ == 0)
{
lean_ctor_set(v___x_898_, 0, v___x_907_);
v___x_909_ = v___x_898_;
goto v_reusejp_908_;
}
else
{
lean_object* v_reuseFailAlloc_910_; 
v_reuseFailAlloc_910_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_910_, 0, v___x_907_);
v___x_909_ = v_reuseFailAlloc_910_;
goto v_reusejp_908_;
}
v_reusejp_908_:
{
return v___x_909_;
}
}
}
}
else
{
lean_object* v_a_912_; lean_object* v___x_914_; uint8_t v_isShared_915_; uint8_t v_isSharedCheck_919_; 
v_a_912_ = lean_ctor_get(v___x_895_, 0);
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_895_);
if (v_isSharedCheck_919_ == 0)
{
v___x_914_ = v___x_895_;
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
else
{
lean_inc(v_a_912_);
lean_dec(v___x_895_);
v___x_914_ = lean_box(0);
v_isShared_915_ = v_isSharedCheck_919_;
goto v_resetjp_913_;
}
v_resetjp_913_:
{
lean_object* v___x_917_; 
if (v_isShared_915_ == 0)
{
v___x_917_ = v___x_914_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v_a_912_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
return v___x_917_;
}
}
}
}
else
{
uint8_t v___x_920_; lean_object* v___x_921_; lean_object* v___x_923_; 
lean_dec_ref(v_arg_878_);
v___x_920_ = 3;
v___x_921_ = lean_box(v___x_920_);
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 0, v___x_921_);
v___x_923_ = v___x_892_;
goto v_reusejp_922_;
}
else
{
lean_object* v_reuseFailAlloc_924_; 
v_reuseFailAlloc_924_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_924_, 0, v___x_921_);
v___x_923_ = v_reuseFailAlloc_924_;
goto v_reusejp_922_;
}
v_reusejp_922_:
{
return v___x_923_;
}
}
}
}
else
{
lean_object* v_a_926_; lean_object* v___x_928_; uint8_t v_isShared_929_; uint8_t v_isSharedCheck_933_; 
lean_dec_ref(v_arg_878_);
v_a_926_ = lean_ctor_get(v___x_889_, 0);
v_isSharedCheck_933_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_933_ == 0)
{
v___x_928_ = v___x_889_;
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
else
{
lean_inc(v_a_926_);
lean_dec(v___x_889_);
v___x_928_ = lean_box(0);
v_isShared_929_ = v_isSharedCheck_933_;
goto v_resetjp_927_;
}
v_resetjp_927_:
{
lean_object* v___x_931_; 
if (v_isShared_929_ == 0)
{
v___x_931_ = v___x_928_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v_a_926_);
v___x_931_ = v_reuseFailAlloc_932_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
return v___x_931_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon___boxed(lean_object* v_pinfos_971_, lean_object* v_i_972_, lean_object* v_arg_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_){
_start:
{
lean_object* v_res_979_; 
v_res_979_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v_pinfos_971_, v_i_972_, v_arg_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_);
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
lean_dec(v_i_972_);
lean_dec_ref(v_pinfos_971_);
return v_res_979_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(lean_object* v_e_980_, lean_object* v_offset_981_){
_start:
{
lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_982_ = lean_unsigned_to_nat(0u);
v___x_983_ = lean_nat_dec_eq(v_offset_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = l_Lean_mkNatLit(v_offset_981_);
v___x_985_ = l_Lean_mkNatAdd(v_e_980_, v___x_984_);
return v___x_985_;
}
else
{
lean_dec(v_offset_981_);
return v_e_980_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_986_; lean_object* v_dummy_987_; 
v___x_986_ = lean_box(0);
v_dummy_987_ = l_Lean_Expr_sort___override(v___x_986_);
return v_dummy_987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(lean_object* v_info_988_, lean_object* v_e_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_){
_start:
{
uint8_t v_fromClass_995_; 
v_fromClass_995_ = lean_ctor_get_uint8(v_info_988_, sizeof(void*)*3);
if (v_fromClass_995_ == 0)
{
lean_object* v___x_996_; 
v___x_996_ = l_Lean_Meta_unfoldDefinition_x3f(v_e_989_, v_fromClass_995_, v_a_990_, v_a_991_, v_a_992_, v_a_993_);
if (lean_obj_tag(v___x_996_) == 0)
{
lean_object* v_a_997_; 
v_a_997_ = lean_ctor_get(v___x_996_, 0);
if (lean_obj_tag(v_a_997_) == 0)
{
return v___x_996_;
}
else
{
lean_object* v_val_998_; lean_object* v___x_999_; lean_object* v___x_1000_; 
lean_inc_ref(v_a_997_);
lean_dec_ref_known(v___x_996_, 1);
v_val_998_ = lean_ctor_get(v_a_997_, 0);
lean_inc(v_val_998_);
lean_dec_ref_known(v_a_997_, 1);
v___x_999_ = l_Lean_Expr_getAppFn(v_val_998_);
v___x_1000_ = l_Lean_Meta_reduceProj_x3f(v___x_999_, v_a_990_, v_a_991_, v_a_992_, v_a_993_);
if (lean_obj_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1001_);
if (lean_obj_tag(v_a_1001_) == 0)
{
lean_dec(v_val_998_);
return v___x_1000_;
}
else
{
lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1023_; 
v_isSharedCheck_1023_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1023_ == 0)
{
lean_object* v_unused_1024_; 
v_unused_1024_ = lean_ctor_get(v___x_1000_, 0);
lean_dec(v_unused_1024_);
v___x_1003_ = v___x_1000_;
v_isShared_1004_ = v_isSharedCheck_1023_;
goto v_resetjp_1002_;
}
else
{
lean_dec(v___x_1000_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1023_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v_val_1005_; lean_object* v___x_1007_; uint8_t v_isShared_1008_; uint8_t v_isSharedCheck_1022_; 
v_val_1005_ = lean_ctor_get(v_a_1001_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_a_1001_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1007_ = v_a_1001_;
v_isShared_1008_ = v_isSharedCheck_1022_;
goto v_resetjp_1006_;
}
else
{
lean_inc(v_val_1005_);
lean_dec(v_a_1001_);
v___x_1007_ = lean_box(0);
v_isShared_1008_ = v_isSharedCheck_1022_;
goto v_resetjp_1006_;
}
v_resetjp_1006_:
{
lean_object* v_dummy_1009_; lean_object* v_nargs_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1017_; 
v_dummy_1009_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0);
v_nargs_1010_ = l_Lean_Expr_getAppNumArgs(v_val_998_);
lean_inc(v_nargs_1010_);
v___x_1011_ = lean_mk_array(v_nargs_1010_, v_dummy_1009_);
v___x_1012_ = lean_unsigned_to_nat(1u);
v___x_1013_ = lean_nat_sub(v_nargs_1010_, v___x_1012_);
lean_dec(v_nargs_1010_);
v___x_1014_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v_val_998_, v___x_1011_, v___x_1013_);
v___x_1015_ = l_Lean_mkAppN(v_val_1005_, v___x_1014_);
lean_dec_ref(v___x_1014_);
if (v_isShared_1008_ == 0)
{
lean_ctor_set(v___x_1007_, 0, v___x_1015_);
v___x_1017_ = v___x_1007_;
goto v_reusejp_1016_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1015_);
v___x_1017_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1016_;
}
v_reusejp_1016_:
{
lean_object* v___x_1019_; 
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 0, v___x_1017_);
v___x_1019_ = v___x_1003_;
goto v_reusejp_1018_;
}
else
{
lean_object* v_reuseFailAlloc_1020_; 
v_reuseFailAlloc_1020_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1020_, 0, v___x_1017_);
v___x_1019_ = v_reuseFailAlloc_1020_;
goto v_reusejp_1018_;
}
v_reusejp_1018_:
{
return v___x_1019_;
}
}
}
}
}
}
else
{
lean_dec(v_val_998_);
return v___x_1000_;
}
}
}
else
{
return v___x_996_;
}
}
else
{
lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_dec_ref(v_e_989_);
v___x_1025_ = lean_box(0);
v___x_1026_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1025_);
return v___x_1026_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___boxed(lean_object* v_info_1027_, lean_object* v_e_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_info_1027_, v_e_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_);
lean_dec(v_a_1032_);
lean_dec_ref(v_a_1031_);
lean_dec(v_a_1030_);
lean_dec_ref(v_a_1029_);
lean_dec_ref(v_info_1027_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(lean_object* v_info_1035_, lean_object* v_e_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_info_1035_, v_e_1036_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_);
return v___x_1044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___boxed(lean_object* v_info_1045_, lean_object* v_e_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v_res_1054_; 
v_res_1054_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f(v_info_1045_, v_e_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
lean_dec_ref(v_info_1045_);
return v_res_1054_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(lean_object* v_e_1055_){
_start:
{
lean_object* v___x_1056_; uint8_t v___x_1057_; 
v___x_1056_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg___closed__3));
v___x_1057_ = l_Lean_Expr_isConstOf(v_e_1055_, v___x_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat___boxed(lean_object* v_e_1058_){
_start:
{
uint8_t v_res_1059_; lean_object* v_r_1060_; 
v_res_1059_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_e_1058_);
lean_dec_ref(v_e_1058_);
v_r_1060_ = lean_box(v_res_1059_);
return v_r_1060_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(lean_object* v_e_1094_){
_start:
{
lean_object* v___x_1095_; lean_object* v___x_1096_; uint8_t v___x_1097_; 
v___x_1095_ = l_Lean_Expr_cleanupAnnotations(v_e_1094_);
v___x_1096_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__1));
v___x_1097_ = l_Lean_Expr_isConstOf(v___x_1095_, v___x_1096_);
if (v___x_1097_ == 0)
{
uint8_t v___x_1098_; 
v___x_1098_ = l_Lean_Expr_isApp(v___x_1095_);
if (v___x_1098_ == 0)
{
lean_dec_ref(v___x_1095_);
return v___x_1098_;
}
else
{
lean_object* v___x_1099_; lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1099_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1095_);
lean_dec_ref(v___x_1095_);
v___x_1100_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__3));
v___x_1101_ = l_Lean_Expr_isConstOf(v___x_1099_, v___x_1100_);
if (v___x_1101_ == 0)
{
uint8_t v___x_1102_; 
v___x_1102_ = l_Lean_Expr_isApp(v___x_1099_);
if (v___x_1102_ == 0)
{
lean_dec_ref(v___x_1099_);
return v___x_1102_;
}
else
{
lean_object* v___x_1103_; uint8_t v___x_1104_; 
v___x_1103_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1099_);
lean_dec_ref(v___x_1099_);
v___x_1104_ = l_Lean_Expr_isApp(v___x_1103_);
if (v___x_1104_ == 0)
{
lean_dec_ref(v___x_1103_);
return v___x_1104_;
}
else
{
lean_object* v___x_1105_; uint8_t v___x_1106_; 
v___x_1105_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1103_);
lean_dec_ref(v___x_1103_);
v___x_1106_ = l_Lean_Expr_isApp(v___x_1105_);
if (v___x_1106_ == 0)
{
lean_dec_ref(v___x_1105_);
return v___x_1106_;
}
else
{
lean_object* v___x_1107_; uint8_t v___x_1108_; 
v___x_1107_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1105_);
lean_dec_ref(v___x_1105_);
v___x_1108_ = l_Lean_Expr_isApp(v___x_1107_);
if (v___x_1108_ == 0)
{
lean_dec_ref(v___x_1107_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; uint8_t v___x_1110_; 
v___x_1109_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1107_);
lean_dec_ref(v___x_1107_);
v___x_1110_ = l_Lean_Expr_isApp(v___x_1109_);
if (v___x_1110_ == 0)
{
lean_dec_ref(v___x_1109_);
return v___x_1110_;
}
else
{
lean_object* v_arg_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v_arg_1111_ = lean_ctor_get(v___x_1109_, 1);
lean_inc_ref(v_arg_1111_);
v___x_1112_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1109_);
lean_dec_ref(v___x_1109_);
v___x_1113_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__6));
v___x_1114_ = l_Lean_Expr_isConstOf(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
lean_object* v___x_1115_; uint8_t v___x_1116_; 
v___x_1115_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__9));
v___x_1116_ = l_Lean_Expr_isConstOf(v___x_1112_, v___x_1115_);
if (v___x_1116_ == 0)
{
lean_object* v___x_1117_; uint8_t v___x_1118_; 
v___x_1117_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__12));
v___x_1118_ = l_Lean_Expr_isConstOf(v___x_1112_, v___x_1117_);
if (v___x_1118_ == 0)
{
lean_object* v___x_1119_; uint8_t v___x_1120_; 
v___x_1119_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__15));
v___x_1120_ = l_Lean_Expr_isConstOf(v___x_1112_, v___x_1119_);
if (v___x_1120_ == 0)
{
lean_object* v___x_1121_; uint8_t v___x_1122_; 
v___x_1121_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___closed__18));
v___x_1122_ = l_Lean_Expr_isConstOf(v___x_1112_, v___x_1121_);
lean_dec_ref(v___x_1112_);
if (v___x_1122_ == 0)
{
lean_dec_ref(v_arg_1111_);
return v___x_1122_;
}
else
{
uint8_t v___x_1123_; 
v___x_1123_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_1111_);
lean_dec_ref(v_arg_1111_);
return v___x_1123_;
}
}
else
{
uint8_t v___x_1124_; 
lean_dec_ref(v___x_1112_);
v___x_1124_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_1111_);
lean_dec_ref(v_arg_1111_);
return v___x_1124_;
}
}
else
{
uint8_t v___x_1125_; 
lean_dec_ref(v___x_1112_);
v___x_1125_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_1111_);
lean_dec_ref(v_arg_1111_);
return v___x_1125_;
}
}
else
{
uint8_t v___x_1126_; 
lean_dec_ref(v___x_1112_);
v___x_1126_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_1111_);
lean_dec_ref(v_arg_1111_);
return v___x_1126_;
}
}
else
{
uint8_t v___x_1127_; 
lean_dec_ref(v___x_1112_);
v___x_1127_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNat(v_arg_1111_);
lean_dec_ref(v_arg_1111_);
return v___x_1127_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1099_);
return v___x_1101_;
}
}
}
else
{
lean_dec_ref(v___x_1095_);
return v___x_1097_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp___boxed(lean_object* v_e_1128_){
_start:
{
uint8_t v_res_1129_; lean_object* v_r_1130_; 
v_res_1129_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(v_e_1128_);
lean_dec_ref(v_e_1128_);
v_r_1130_ = lean_box(v_res_1129_);
return v_r_1130_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1(void){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1132_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__0));
v___x_1133_ = l_Lean_stringToMessageData(v___x_1132_);
return v___x_1133_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3(void){
_start:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; 
v___x_1135_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__2));
v___x_1136_ = l_Lean_stringToMessageData(v___x_1135_);
return v___x_1136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(lean_object* v_e_1137_, lean_object* v_inst_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_){
_start:
{
lean_object* v___x_1146_; 
lean_inc_ref(v_inst_1138_);
lean_inc_ref(v_e_1137_);
v___x_1146_ = l_Lean_Meta_Sym_isDefEqI___redArg(v_e_1137_, v_inst_1138_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_);
if (lean_obj_tag(v___x_1146_) == 0)
{
lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1197_; 
v_a_1147_ = lean_ctor_get(v___x_1146_, 0);
v_isSharedCheck_1197_ = !lean_is_exclusive(v___x_1146_);
if (v_isSharedCheck_1197_ == 0)
{
v___x_1149_ = v___x_1146_;
v_isShared_1150_ = v_isSharedCheck_1197_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_dec(v___x_1146_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1197_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
uint8_t v___x_1151_; 
v___x_1151_ = lean_unbox(v_a_1147_);
lean_dec(v_a_1147_);
if (v___x_1151_ == 0)
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; 
lean_del_object(v___x_1149_);
v___x_1152_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1);
lean_inc_ref(v_e_1137_);
v___x_1153_ = l_Lean_indentExpr(v_e_1137_);
v___x_1154_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1154_, 0, v___x_1152_);
lean_ctor_set(v___x_1154_, 1, v___x_1153_);
v___x_1155_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__3);
v___x_1156_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1156_, 0, v___x_1154_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = l_Lean_indentExpr(v_inst_1138_);
v___x_1158_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1156_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
v___x_1159_ = l_Lean_Meta_Sym_getConfig___redArg(v_a_1139_);
if (lean_obj_tag(v___x_1159_) == 0)
{
lean_object* v_a_1160_; lean_object* v___x_1162_; uint8_t v_isShared_1163_; uint8_t v_isSharedCheck_1185_; 
v_a_1160_ = lean_ctor_get(v___x_1159_, 0);
v_isSharedCheck_1185_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1185_ == 0)
{
v___x_1162_ = v___x_1159_;
v_isShared_1163_ = v_isSharedCheck_1185_;
goto v_resetjp_1161_;
}
else
{
lean_inc(v_a_1160_);
lean_dec(v___x_1159_);
v___x_1162_ = lean_box(0);
v_isShared_1163_ = v_isSharedCheck_1185_;
goto v_resetjp_1161_;
}
v_resetjp_1161_:
{
uint8_t v_verbose_1164_; 
v_verbose_1164_ = lean_ctor_get_uint8(v_a_1160_, 0);
lean_dec(v_a_1160_);
if (v_verbose_1164_ == 0)
{
lean_object* v___x_1166_; 
lean_dec_ref_known(v___x_1158_, 2);
if (v_isShared_1163_ == 0)
{
lean_ctor_set(v___x_1162_, 0, v_e_1137_);
v___x_1166_ = v___x_1162_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_e_1137_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
else
{
lean_object* v___x_1168_; 
lean_del_object(v___x_1162_);
v___x_1168_ = l_Lean_Meta_Sym_reportIssue(v___x_1158_, v_a_1139_, v_a_1140_, v_a_1141_, v_a_1142_, v_a_1143_, v_a_1144_);
if (lean_obj_tag(v___x_1168_) == 0)
{
lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1175_; 
v_isSharedCheck_1175_ = !lean_is_exclusive(v___x_1168_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; 
v_unused_1176_ = lean_ctor_get(v___x_1168_, 0);
lean_dec(v_unused_1176_);
v___x_1170_ = v___x_1168_;
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
else
{
lean_dec(v___x_1168_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1175_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v___x_1173_; 
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v_e_1137_);
v___x_1173_ = v___x_1170_;
goto v_reusejp_1172_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_e_1137_);
v___x_1173_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1172_;
}
v_reusejp_1172_:
{
return v___x_1173_;
}
}
}
else
{
lean_object* v_a_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1184_; 
lean_dec_ref(v_e_1137_);
v_a_1177_ = lean_ctor_get(v___x_1168_, 0);
v_isSharedCheck_1184_ = !lean_is_exclusive(v___x_1168_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1179_ = v___x_1168_;
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_a_1177_);
lean_dec(v___x_1168_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1184_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1182_; 
if (v_isShared_1180_ == 0)
{
v___x_1182_ = v___x_1179_;
goto v_reusejp_1181_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_a_1177_);
v___x_1182_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1181_;
}
v_reusejp_1181_:
{
return v___x_1182_;
}
}
}
}
}
}
else
{
lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1193_; 
lean_dec_ref_known(v___x_1158_, 2);
lean_dec_ref(v_e_1137_);
v_a_1186_ = lean_ctor_get(v___x_1159_, 0);
v_isSharedCheck_1193_ = !lean_is_exclusive(v___x_1159_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1188_ = v___x_1159_;
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_dec(v___x_1159_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1193_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
if (v_isShared_1189_ == 0)
{
v___x_1191_ = v___x_1188_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_a_1186_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
return v___x_1191_;
}
}
}
}
else
{
lean_object* v___x_1195_; 
lean_dec_ref(v_e_1137_);
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 0, v_inst_1138_);
v___x_1195_ = v___x_1149_;
goto v_reusejp_1194_;
}
else
{
lean_object* v_reuseFailAlloc_1196_; 
v_reuseFailAlloc_1196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1196_, 0, v_inst_1138_);
v___x_1195_ = v_reuseFailAlloc_1196_;
goto v_reusejp_1194_;
}
v_reusejp_1194_:
{
return v___x_1195_;
}
}
}
}
else
{
lean_object* v_a_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1205_; 
lean_dec_ref(v_inst_1138_);
lean_dec_ref(v_e_1137_);
v_a_1198_ = lean_ctor_get(v___x_1146_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1146_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1200_ = v___x_1146_;
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_a_1198_);
lean_dec(v___x_1146_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1205_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1201_ == 0)
{
v___x_1203_ = v___x_1200_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v_a_1198_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___boxed(lean_object* v_e_1206_, lean_object* v_inst_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_e_1206_, v_inst_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
return v_res_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0(lean_object* v_k_1216_, uint8_t v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v_b_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1226_ = lean_box(v___y_1217_);
lean_inc(v___y_1224_);
lean_inc_ref(v___y_1223_);
lean_inc(v___y_1222_);
lean_inc_ref(v___y_1221_);
lean_inc(v___y_1219_);
lean_inc_ref(v___y_1218_);
v___x_1227_ = lean_apply_9(v_k_1216_, v_b_1220_, v___x_1226_, v___y_1218_, v___y_1219_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_, lean_box(0));
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0___boxed(lean_object* v_k_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v_b_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
uint8_t v___y_69108__boxed_1238_; lean_object* v_res_1239_; 
v___y_69108__boxed_1238_ = lean_unbox(v___y_1229_);
v_res_1239_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0(v_k_1228_, v___y_69108__boxed_1238_, v___y_1230_, v___y_1231_, v_b_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
lean_dec(v___y_1236_);
lean_dec_ref(v___y_1235_);
lean_dec(v___y_1234_);
lean_dec_ref(v___y_1233_);
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(lean_object* v_name_1240_, uint8_t v_bi_1241_, lean_object* v_type_1242_, lean_object* v_k_1243_, uint8_t v_kind_1244_, uint8_t v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
lean_object* v___x_1253_; lean_object* v___f_1254_; lean_object* v___x_1255_; 
v___x_1253_ = lean_box(v___y_1245_);
lean_inc(v___y_1247_);
lean_inc_ref(v___y_1246_);
v___f_1254_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1254_, 0, v_k_1243_);
lean_closure_set(v___f_1254_, 1, v___x_1253_);
lean_closure_set(v___f_1254_, 2, v___y_1246_);
lean_closure_set(v___f_1254_, 3, v___y_1247_);
v___x_1255_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_1240_, v_bi_1241_, v_type_1242_, v___f_1254_, v_kind_1244_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
if (lean_obj_tag(v___x_1255_) == 0)
{
return v___x_1255_;
}
else
{
lean_object* v_a_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1263_; 
v_a_1256_ = lean_ctor_get(v___x_1255_, 0);
v_isSharedCheck_1263_ = !lean_is_exclusive(v___x_1255_);
if (v_isSharedCheck_1263_ == 0)
{
v___x_1258_ = v___x_1255_;
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_a_1256_);
lean_dec(v___x_1255_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1263_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1261_; 
if (v_isShared_1259_ == 0)
{
v___x_1261_ = v___x_1258_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v_a_1256_);
v___x_1261_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
return v___x_1261_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg___boxed(lean_object* v_name_1264_, lean_object* v_bi_1265_, lean_object* v_type_1266_, lean_object* v_k_1267_, lean_object* v_kind_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_){
_start:
{
uint8_t v_bi_boxed_1277_; uint8_t v_kind_boxed_1278_; uint8_t v___y_69136__boxed_1279_; lean_object* v_res_1280_; 
v_bi_boxed_1277_ = lean_unbox(v_bi_1265_);
v_kind_boxed_1278_ = lean_unbox(v_kind_1268_);
v___y_69136__boxed_1279_ = lean_unbox(v___y_1269_);
v_res_1280_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(v_name_1264_, v_bi_boxed_1277_, v_type_1266_, v_k_1267_, v_kind_boxed_1278_, v___y_69136__boxed_1279_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(lean_object* v_a_1281_, lean_object* v_b_1282_, lean_object* v_x_1283_){
_start:
{
if (lean_obj_tag(v_x_1283_) == 0)
{
lean_dec(v_b_1282_);
lean_dec_ref(v_a_1281_);
return v_x_1283_;
}
else
{
lean_object* v_key_1284_; lean_object* v_value_1285_; lean_object* v_tail_1286_; lean_object* v___x_1288_; uint8_t v_isShared_1289_; uint8_t v_isSharedCheck_1298_; 
v_key_1284_ = lean_ctor_get(v_x_1283_, 0);
v_value_1285_ = lean_ctor_get(v_x_1283_, 1);
v_tail_1286_ = lean_ctor_get(v_x_1283_, 2);
v_isSharedCheck_1298_ = !lean_is_exclusive(v_x_1283_);
if (v_isSharedCheck_1298_ == 0)
{
v___x_1288_ = v_x_1283_;
v_isShared_1289_ = v_isSharedCheck_1298_;
goto v_resetjp_1287_;
}
else
{
lean_inc(v_tail_1286_);
lean_inc(v_value_1285_);
lean_inc(v_key_1284_);
lean_dec(v_x_1283_);
v___x_1288_ = lean_box(0);
v_isShared_1289_ = v_isSharedCheck_1298_;
goto v_resetjp_1287_;
}
v_resetjp_1287_:
{
uint8_t v___x_1290_; 
v___x_1290_ = lean_expr_eqv(v_key_1284_, v_a_1281_);
if (v___x_1290_ == 0)
{
lean_object* v___x_1291_; lean_object* v___x_1293_; 
v___x_1291_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_1281_, v_b_1282_, v_tail_1286_);
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 2, v___x_1291_);
v___x_1293_ = v___x_1288_;
goto v_reusejp_1292_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v_key_1284_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_value_1285_);
lean_ctor_set(v_reuseFailAlloc_1294_, 2, v___x_1291_);
v___x_1293_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1292_;
}
v_reusejp_1292_:
{
return v___x_1293_;
}
}
else
{
lean_object* v___x_1296_; 
lean_dec(v_value_1285_);
lean_dec(v_key_1284_);
if (v_isShared_1289_ == 0)
{
lean_ctor_set(v___x_1288_, 1, v_b_1282_);
lean_ctor_set(v___x_1288_, 0, v_a_1281_);
v___x_1296_ = v___x_1288_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v_a_1281_);
lean_ctor_set(v_reuseFailAlloc_1297_, 1, v_b_1282_);
lean_ctor_set(v_reuseFailAlloc_1297_, 2, v_tail_1286_);
v___x_1296_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
return v___x_1296_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(lean_object* v_a_1299_, lean_object* v_x_1300_){
_start:
{
if (lean_obj_tag(v_x_1300_) == 0)
{
uint8_t v___x_1301_; 
v___x_1301_ = 0;
return v___x_1301_;
}
else
{
lean_object* v_key_1302_; lean_object* v_tail_1303_; uint8_t v___x_1304_; 
v_key_1302_ = lean_ctor_get(v_x_1300_, 0);
v_tail_1303_ = lean_ctor_get(v_x_1300_, 2);
v___x_1304_ = lean_expr_eqv(v_key_1302_, v_a_1299_);
if (v___x_1304_ == 0)
{
v_x_1300_ = v_tail_1303_;
goto _start;
}
else
{
return v___x_1304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg___boxed(lean_object* v_a_1306_, lean_object* v_x_1307_){
_start:
{
uint8_t v_res_1308_; lean_object* v_r_1309_; 
v_res_1308_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_1306_, v_x_1307_);
lean_dec(v_x_1307_);
lean_dec_ref(v_a_1306_);
v_r_1309_ = lean_box(v_res_1308_);
return v_r_1309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36___redArg(lean_object* v_x_1310_, lean_object* v_x_1311_){
_start:
{
if (lean_obj_tag(v_x_1311_) == 0)
{
return v_x_1310_;
}
else
{
lean_object* v_key_1312_; lean_object* v_value_1313_; lean_object* v_tail_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1337_; 
v_key_1312_ = lean_ctor_get(v_x_1311_, 0);
v_value_1313_ = lean_ctor_get(v_x_1311_, 1);
v_tail_1314_ = lean_ctor_get(v_x_1311_, 2);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_x_1311_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1316_ = v_x_1311_;
v_isShared_1317_ = v_isSharedCheck_1337_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_tail_1314_);
lean_inc(v_value_1313_);
lean_inc(v_key_1312_);
lean_dec(v_x_1311_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1337_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v_fold_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; size_t v___x_1326_; size_t v___x_1327_; size_t v___x_1328_; size_t v___x_1329_; size_t v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1333_; 
v___x_1318_ = lean_array_get_size(v_x_1310_);
v___x_1319_ = l_Lean_Expr_hash(v_key_1312_);
v___x_1320_ = 32ULL;
v___x_1321_ = lean_uint64_shift_right(v___x_1319_, v___x_1320_);
v_fold_1322_ = lean_uint64_xor(v___x_1319_, v___x_1321_);
v___x_1323_ = 16ULL;
v___x_1324_ = lean_uint64_shift_right(v_fold_1322_, v___x_1323_);
v___x_1325_ = lean_uint64_xor(v_fold_1322_, v___x_1324_);
v___x_1326_ = lean_uint64_to_usize(v___x_1325_);
v___x_1327_ = lean_usize_of_nat(v___x_1318_);
v___x_1328_ = ((size_t)1ULL);
v___x_1329_ = lean_usize_sub(v___x_1327_, v___x_1328_);
v___x_1330_ = lean_usize_land(v___x_1326_, v___x_1329_);
v___x_1331_ = lean_array_uget_borrowed(v_x_1310_, v___x_1330_);
lean_inc(v___x_1331_);
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 2, v___x_1331_);
v___x_1333_ = v___x_1316_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_key_1312_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_value_1313_);
lean_ctor_set(v_reuseFailAlloc_1336_, 2, v___x_1331_);
v___x_1333_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
lean_object* v___x_1334_; 
v___x_1334_ = lean_array_uset(v_x_1310_, v___x_1330_, v___x_1333_);
v_x_1310_ = v___x_1334_;
v_x_1311_ = v_tail_1314_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(lean_object* v_i_1338_, lean_object* v_source_1339_, lean_object* v_target_1340_){
_start:
{
lean_object* v___x_1341_; uint8_t v___x_1342_; 
v___x_1341_ = lean_array_get_size(v_source_1339_);
v___x_1342_ = lean_nat_dec_lt(v_i_1338_, v___x_1341_);
if (v___x_1342_ == 0)
{
lean_dec_ref(v_source_1339_);
lean_dec(v_i_1338_);
return v_target_1340_;
}
else
{
lean_object* v_es_1343_; lean_object* v___x_1344_; lean_object* v_source_1345_; lean_object* v_target_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v_es_1343_ = lean_array_fget(v_source_1339_, v_i_1338_);
v___x_1344_ = lean_box(0);
v_source_1345_ = lean_array_fset(v_source_1339_, v_i_1338_, v___x_1344_);
v_target_1346_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36___redArg(v_target_1340_, v_es_1343_);
v___x_1347_ = lean_unsigned_to_nat(1u);
v___x_1348_ = lean_nat_add(v_i_1338_, v___x_1347_);
lean_dec(v_i_1338_);
v_i_1338_ = v___x_1348_;
v_source_1339_ = v_source_1345_;
v_target_1340_ = v_target_1346_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(lean_object* v_data_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v_nbuckets_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1351_ = lean_array_get_size(v_data_1350_);
v___x_1352_ = lean_unsigned_to_nat(2u);
v_nbuckets_1353_ = lean_nat_mul(v___x_1351_, v___x_1352_);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1355_ = lean_box(0);
v___x_1356_ = lean_mk_array(v_nbuckets_1353_, v___x_1355_);
v___x_1357_ = lean_array_propagate_mark(v_data_1350_, v___x_1356_);
v___x_1358_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(v___x_1354_, v_data_1350_, v___x_1357_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(lean_object* v_m_1359_, lean_object* v_a_1360_, lean_object* v_b_1361_){
_start:
{
lean_object* v_size_1362_; lean_object* v_buckets_1363_; lean_object* v___x_1365_; uint8_t v_isShared_1366_; uint8_t v_isSharedCheck_1406_; 
v_size_1362_ = lean_ctor_get(v_m_1359_, 0);
v_buckets_1363_ = lean_ctor_get(v_m_1359_, 1);
v_isSharedCheck_1406_ = !lean_is_exclusive(v_m_1359_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1365_ = v_m_1359_;
v_isShared_1366_ = v_isSharedCheck_1406_;
goto v_resetjp_1364_;
}
else
{
lean_inc(v_buckets_1363_);
lean_inc(v_size_1362_);
lean_dec(v_m_1359_);
v___x_1365_ = lean_box(0);
v_isShared_1366_ = v_isSharedCheck_1406_;
goto v_resetjp_1364_;
}
v_resetjp_1364_:
{
lean_object* v___x_1367_; uint64_t v___x_1368_; uint64_t v___x_1369_; uint64_t v___x_1370_; uint64_t v_fold_1371_; uint64_t v___x_1372_; uint64_t v___x_1373_; uint64_t v___x_1374_; size_t v___x_1375_; size_t v___x_1376_; size_t v___x_1377_; size_t v___x_1378_; size_t v___x_1379_; lean_object* v_bkt_1380_; uint8_t v___x_1381_; 
v___x_1367_ = lean_array_get_size(v_buckets_1363_);
v___x_1368_ = l_Lean_Expr_hash(v_a_1360_);
v___x_1369_ = 32ULL;
v___x_1370_ = lean_uint64_shift_right(v___x_1368_, v___x_1369_);
v_fold_1371_ = lean_uint64_xor(v___x_1368_, v___x_1370_);
v___x_1372_ = 16ULL;
v___x_1373_ = lean_uint64_shift_right(v_fold_1371_, v___x_1372_);
v___x_1374_ = lean_uint64_xor(v_fold_1371_, v___x_1373_);
v___x_1375_ = lean_uint64_to_usize(v___x_1374_);
v___x_1376_ = lean_usize_of_nat(v___x_1367_);
v___x_1377_ = ((size_t)1ULL);
v___x_1378_ = lean_usize_sub(v___x_1376_, v___x_1377_);
v___x_1379_ = lean_usize_land(v___x_1375_, v___x_1378_);
v_bkt_1380_ = lean_array_uget_borrowed(v_buckets_1363_, v___x_1379_);
v___x_1381_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_1360_, v_bkt_1380_);
if (v___x_1381_ == 0)
{
lean_object* v___x_1382_; lean_object* v_size_x27_1383_; lean_object* v___x_1384_; lean_object* v_buckets_x27_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___x_1389_; lean_object* v___x_1390_; uint8_t v___x_1391_; 
v___x_1382_ = lean_unsigned_to_nat(1u);
v_size_x27_1383_ = lean_nat_add(v_size_1362_, v___x_1382_);
lean_dec(v_size_1362_);
lean_inc(v_bkt_1380_);
v___x_1384_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1384_, 0, v_a_1360_);
lean_ctor_set(v___x_1384_, 1, v_b_1361_);
lean_ctor_set(v___x_1384_, 2, v_bkt_1380_);
v_buckets_x27_1385_ = lean_array_uset(v_buckets_1363_, v___x_1379_, v___x_1384_);
v___x_1386_ = lean_unsigned_to_nat(4u);
v___x_1387_ = lean_nat_mul(v_size_x27_1383_, v___x_1386_);
v___x_1388_ = lean_unsigned_to_nat(3u);
v___x_1389_ = lean_nat_div(v___x_1387_, v___x_1388_);
lean_dec(v___x_1387_);
v___x_1390_ = lean_array_get_size(v_buckets_x27_1385_);
v___x_1391_ = lean_nat_dec_le(v___x_1389_, v___x_1390_);
lean_dec(v___x_1389_);
if (v___x_1391_ == 0)
{
lean_object* v_val_1392_; lean_object* v___x_1394_; 
v_val_1392_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(v_buckets_x27_1385_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 1, v_val_1392_);
lean_ctor_set(v___x_1365_, 0, v_size_x27_1383_);
v___x_1394_ = v___x_1365_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1395_; 
v_reuseFailAlloc_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1395_, 0, v_size_x27_1383_);
lean_ctor_set(v_reuseFailAlloc_1395_, 1, v_val_1392_);
v___x_1394_ = v_reuseFailAlloc_1395_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
return v___x_1394_;
}
}
else
{
lean_object* v___x_1397_; 
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 1, v_buckets_x27_1385_);
lean_ctor_set(v___x_1365_, 0, v_size_x27_1383_);
v___x_1397_ = v___x_1365_;
goto v_reusejp_1396_;
}
else
{
lean_object* v_reuseFailAlloc_1398_; 
v_reuseFailAlloc_1398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1398_, 0, v_size_x27_1383_);
lean_ctor_set(v_reuseFailAlloc_1398_, 1, v_buckets_x27_1385_);
v___x_1397_ = v_reuseFailAlloc_1398_;
goto v_reusejp_1396_;
}
v_reusejp_1396_:
{
return v___x_1397_;
}
}
}
else
{
lean_object* v___x_1399_; lean_object* v_buckets_x27_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1404_; 
lean_inc(v_bkt_1380_);
v___x_1399_ = lean_box(0);
v_buckets_x27_1400_ = lean_array_uset(v_buckets_1363_, v___x_1379_, v___x_1399_);
v___x_1401_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_1360_, v_b_1361_, v_bkt_1380_);
v___x_1402_ = lean_array_uset(v_buckets_x27_1400_, v___x_1379_, v___x_1401_);
if (v_isShared_1366_ == 0)
{
lean_ctor_set(v___x_1365_, 1, v___x_1402_);
v___x_1404_ = v___x_1365_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_size_1362_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
return v___x_1404_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(lean_object* v_declName_1407_, lean_object* v___y_1408_){
_start:
{
lean_object* v___x_1410_; lean_object* v_env_1411_; uint8_t v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; 
v___x_1410_ = lean_st_ref_get(v___y_1408_);
v_env_1411_ = lean_ctor_get(v___x_1410_, 0);
lean_inc_ref(v_env_1411_);
lean_dec(v___x_1410_);
v___x_1412_ = l_Lean_Meta_isMatcherCore(v_env_1411_, v_declName_1407_);
v___x_1413_ = lean_box(v___x_1412_);
v___x_1414_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1414_, 0, v___x_1413_);
return v___x_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg___boxed(lean_object* v_declName_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v_res_1418_; 
v_res_1418_ = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_1415_, v___y_1416_);
lean_dec(v___y_1416_);
return v_res_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(lean_object* v_declName_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v___x_1422_; lean_object* v_env_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v___x_1422_ = lean_st_ref_get(v___y_1420_);
v_env_1423_ = lean_ctor_get(v___x_1422_, 0);
lean_inc_ref(v_env_1423_);
lean_dec(v___x_1422_);
v___x_1424_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_1423_, v_declName_1419_);
v___x_1425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1424_);
return v___x_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg___boxed(lean_object* v_declName_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_1426_, v___y_1427_);
lean_dec(v___y_1427_);
return v_res_1429_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(lean_object* v_msgData_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v___x_1436_; lean_object* v_env_1437_; uint8_t v___x_1438_; lean_object* v_env_1439_; lean_object* v___x_1440_; lean_object* v_toCold_1441_; lean_object* v_mctx_1442_; lean_object* v_lctx_1443_; lean_object* v_options_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; 
v___x_1436_ = lean_st_ref_get(v___y_1434_);
v_env_1437_ = lean_ctor_get(v___x_1436_, 0);
lean_inc_ref(v_env_1437_);
lean_dec(v___x_1436_);
v___x_1438_ = 0;
v_env_1439_ = l_Lean_Environment_setRecordingDeps(v_env_1437_, v___x_1438_);
v___x_1440_ = lean_st_ref_get(v___y_1432_);
v_toCold_1441_ = lean_ctor_get(v___y_1433_, 0);
v_mctx_1442_ = lean_ctor_get(v___x_1440_, 0);
lean_inc_ref(v_mctx_1442_);
lean_dec(v___x_1440_);
v_lctx_1443_ = lean_ctor_get(v___y_1431_, 2);
v_options_1444_ = lean_ctor_get(v_toCold_1441_, 2);
lean_inc_ref(v_options_1444_);
lean_inc_ref(v_lctx_1443_);
v___x_1445_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1445_, 0, v_env_1439_);
lean_ctor_set(v___x_1445_, 1, v_mctx_1442_);
lean_ctor_set(v___x_1445_, 2, v_lctx_1443_);
lean_ctor_set(v___x_1445_, 3, v_options_1444_);
v___x_1446_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1446_, 0, v___x_1445_);
lean_ctor_set(v___x_1446_, 1, v_msgData_1430_);
v___x_1447_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1446_);
return v___x_1447_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24___boxed(lean_object* v_msgData_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(v_msgData_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1450_);
lean_dec_ref(v___y_1449_);
return v_res_1454_;
}
}
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_1455_; double v___x_1456_; 
v___x_1455_ = lean_unsigned_to_nat(0u);
v___x_1456_ = lean_float_of_nat(v___x_1455_);
return v___x_1456_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(lean_object* v_cls_1460_, lean_object* v_msg_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_){
_start:
{
lean_object* v_ref_1467_; lean_object* v___x_1468_; lean_object* v_a_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1514_; 
v_ref_1467_ = lean_ctor_get(v___y_1464_, 2);
v___x_1468_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11_spec__24(v_msg_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v_a_1469_ = lean_ctor_get(v___x_1468_, 0);
v_isSharedCheck_1514_ = !lean_is_exclusive(v___x_1468_);
if (v_isSharedCheck_1514_ == 0)
{
v___x_1471_ = v___x_1468_;
v_isShared_1472_ = v_isSharedCheck_1514_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_a_1469_);
lean_dec(v___x_1468_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1514_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v_traceState_1474_; lean_object* v_env_1475_; lean_object* v_nextMacroScope_1476_; lean_object* v_ngen_1477_; lean_object* v_auxDeclNGen_1478_; lean_object* v_cache_1479_; lean_object* v_recordedDeps_1480_; lean_object* v_messages_1481_; lean_object* v_infoState_1482_; lean_object* v_snapshotTasks_1483_; lean_object* v___x_1485_; uint8_t v_isShared_1486_; uint8_t v_isSharedCheck_1513_; 
v___x_1473_ = lean_st_ref_take(v___y_1465_);
v_traceState_1474_ = lean_ctor_get(v___x_1473_, 4);
v_env_1475_ = lean_ctor_get(v___x_1473_, 0);
v_nextMacroScope_1476_ = lean_ctor_get(v___x_1473_, 1);
v_ngen_1477_ = lean_ctor_get(v___x_1473_, 2);
v_auxDeclNGen_1478_ = lean_ctor_get(v___x_1473_, 3);
v_cache_1479_ = lean_ctor_get(v___x_1473_, 5);
v_recordedDeps_1480_ = lean_ctor_get(v___x_1473_, 6);
v_messages_1481_ = lean_ctor_get(v___x_1473_, 7);
v_infoState_1482_ = lean_ctor_get(v___x_1473_, 8);
v_snapshotTasks_1483_ = lean_ctor_get(v___x_1473_, 9);
v_isSharedCheck_1513_ = !lean_is_exclusive(v___x_1473_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1485_ = v___x_1473_;
v_isShared_1486_ = v_isSharedCheck_1513_;
goto v_resetjp_1484_;
}
else
{
lean_inc(v_snapshotTasks_1483_);
lean_inc(v_infoState_1482_);
lean_inc(v_messages_1481_);
lean_inc(v_recordedDeps_1480_);
lean_inc(v_cache_1479_);
lean_inc(v_traceState_1474_);
lean_inc(v_auxDeclNGen_1478_);
lean_inc(v_ngen_1477_);
lean_inc(v_nextMacroScope_1476_);
lean_inc(v_env_1475_);
lean_dec(v___x_1473_);
v___x_1485_ = lean_box(0);
v_isShared_1486_ = v_isSharedCheck_1513_;
goto v_resetjp_1484_;
}
v_resetjp_1484_:
{
uint64_t v_tid_1487_; lean_object* v_traces_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1512_; 
v_tid_1487_ = lean_ctor_get_uint64(v_traceState_1474_, sizeof(void*)*1);
v_traces_1488_ = lean_ctor_get(v_traceState_1474_, 0);
v_isSharedCheck_1512_ = !lean_is_exclusive(v_traceState_1474_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1490_ = v_traceState_1474_;
v_isShared_1491_ = v_isSharedCheck_1512_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_traces_1488_);
lean_dec(v_traceState_1474_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1512_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; double v___x_1494_; uint8_t v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1503_; 
v___x_1492_ = lean_box(0);
v___x_1493_ = lean_box(0);
v___x_1494_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__0);
v___x_1495_ = 0;
v___x_1496_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__1));
v___x_1497_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1497_, 0, v_cls_1460_);
lean_ctor_set(v___x_1497_, 1, v___x_1493_);
lean_ctor_set(v___x_1497_, 2, v___x_1496_);
lean_ctor_set_float(v___x_1497_, sizeof(void*)*3, v___x_1494_);
lean_ctor_set_float(v___x_1497_, sizeof(void*)*3 + 8, v___x_1494_);
lean_ctor_set_uint8(v___x_1497_, sizeof(void*)*3 + 16, v___x_1495_);
v___x_1498_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___closed__2));
v___x_1499_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1499_, 0, v___x_1497_);
lean_ctor_set(v___x_1499_, 1, v_a_1469_);
lean_ctor_set(v___x_1499_, 2, v___x_1498_);
lean_inc(v_ref_1467_);
v___x_1500_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1500_, 0, v_ref_1467_);
lean_ctor_set(v___x_1500_, 1, v___x_1499_);
v___x_1501_ = l_Lean_PersistentArray_push___redArg(v_traces_1488_, v___x_1500_);
if (v_isShared_1491_ == 0)
{
lean_ctor_set(v___x_1490_, 0, v___x_1501_);
v___x_1503_ = v___x_1490_;
goto v_reusejp_1502_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1501_);
lean_ctor_set_uint64(v_reuseFailAlloc_1511_, sizeof(void*)*1, v_tid_1487_);
v___x_1503_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1502_;
}
v_reusejp_1502_:
{
lean_object* v___x_1505_; 
if (v_isShared_1486_ == 0)
{
lean_ctor_set(v___x_1485_, 4, v___x_1503_);
v___x_1505_ = v___x_1485_;
goto v_reusejp_1504_;
}
else
{
lean_object* v_reuseFailAlloc_1510_; 
v_reuseFailAlloc_1510_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1510_, 0, v_env_1475_);
lean_ctor_set(v_reuseFailAlloc_1510_, 1, v_nextMacroScope_1476_);
lean_ctor_set(v_reuseFailAlloc_1510_, 2, v_ngen_1477_);
lean_ctor_set(v_reuseFailAlloc_1510_, 3, v_auxDeclNGen_1478_);
lean_ctor_set(v_reuseFailAlloc_1510_, 4, v___x_1503_);
lean_ctor_set(v_reuseFailAlloc_1510_, 5, v_cache_1479_);
lean_ctor_set(v_reuseFailAlloc_1510_, 6, v_recordedDeps_1480_);
lean_ctor_set(v_reuseFailAlloc_1510_, 7, v_messages_1481_);
lean_ctor_set(v_reuseFailAlloc_1510_, 8, v_infoState_1482_);
lean_ctor_set(v_reuseFailAlloc_1510_, 9, v_snapshotTasks_1483_);
v___x_1505_ = v_reuseFailAlloc_1510_;
goto v_reusejp_1504_;
}
v_reusejp_1504_:
{
lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1506_ = lean_st_ref_put(v___y_1465_, v___x_1505_);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 0, v___x_1492_);
v___x_1508_ = v___x_1471_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1492_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
return v___x_1508_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg___boxed(lean_object* v_cls_1515_, lean_object* v_msg_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v_res_1522_; 
v_res_1522_ = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v_cls_1515_, v_msg_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec(v___y_1518_);
lean_dec_ref(v___y_1517_);
return v_res_1522_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(lean_object* v_a_1523_, lean_object* v_x_1524_){
_start:
{
if (lean_obj_tag(v_x_1524_) == 0)
{
lean_object* v___x_1525_; 
v___x_1525_ = lean_box(0);
return v___x_1525_;
}
else
{
lean_object* v_key_1526_; lean_object* v_value_1527_; lean_object* v_tail_1528_; uint8_t v___x_1529_; 
v_key_1526_ = lean_ctor_get(v_x_1524_, 0);
v_value_1527_ = lean_ctor_get(v_x_1524_, 1);
v_tail_1528_ = lean_ctor_get(v_x_1524_, 2);
v___x_1529_ = lean_expr_eqv(v_key_1526_, v_a_1523_);
if (v___x_1529_ == 0)
{
v_x_1524_ = v_tail_1528_;
goto _start;
}
else
{
lean_object* v___x_1531_; 
lean_inc(v_value_1527_);
v___x_1531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1531_, 0, v_value_1527_);
return v___x_1531_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg___boxed(lean_object* v_a_1532_, lean_object* v_x_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_1532_, v_x_1533_);
lean_dec(v_x_1533_);
lean_dec_ref(v_a_1532_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(lean_object* v_m_1535_, lean_object* v_a_1536_){
_start:
{
lean_object* v_buckets_1537_; lean_object* v___x_1538_; uint64_t v___x_1539_; uint64_t v___x_1540_; uint64_t v___x_1541_; uint64_t v_fold_1542_; uint64_t v___x_1543_; uint64_t v___x_1544_; uint64_t v___x_1545_; size_t v___x_1546_; size_t v___x_1547_; size_t v___x_1548_; size_t v___x_1549_; size_t v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v_buckets_1537_ = lean_ctor_get(v_m_1535_, 1);
v___x_1538_ = lean_array_get_size(v_buckets_1537_);
v___x_1539_ = l_Lean_Expr_hash(v_a_1536_);
v___x_1540_ = 32ULL;
v___x_1541_ = lean_uint64_shift_right(v___x_1539_, v___x_1540_);
v_fold_1542_ = lean_uint64_xor(v___x_1539_, v___x_1541_);
v___x_1543_ = 16ULL;
v___x_1544_ = lean_uint64_shift_right(v_fold_1542_, v___x_1543_);
v___x_1545_ = lean_uint64_xor(v_fold_1542_, v___x_1544_);
v___x_1546_ = lean_uint64_to_usize(v___x_1545_);
v___x_1547_ = lean_usize_of_nat(v___x_1538_);
v___x_1548_ = ((size_t)1ULL);
v___x_1549_ = lean_usize_sub(v___x_1547_, v___x_1548_);
v___x_1550_ = lean_usize_land(v___x_1546_, v___x_1549_);
v___x_1551_ = lean_array_uget_borrowed(v_buckets_1537_, v___x_1550_);
v___x_1552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_1536_, v___x_1551_);
return v___x_1552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg___boxed(lean_object* v_m_1553_, lean_object* v_a_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_m_1553_, v_a_1554_);
lean_dec_ref(v_a_1554_);
lean_dec_ref(v_m_1553_);
return v_res_1555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg(lean_object* v_name_1556_, lean_object* v_type_1557_, lean_object* v_val_1558_, lean_object* v_k_1559_, uint8_t v_nondep_1560_, uint8_t v_kind_1561_, uint8_t v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_){
_start:
{
lean_object* v___x_1570_; lean_object* v___f_1571_; lean_object* v___x_1572_; 
v___x_1570_ = lean_box(v___y_1562_);
lean_inc(v___y_1564_);
lean_inc_ref(v___y_1563_);
v___f_1571_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___lam__0___boxed), 10, 4);
lean_closure_set(v___f_1571_, 0, v_k_1559_);
lean_closure_set(v___f_1571_, 1, v___x_1570_);
lean_closure_set(v___f_1571_, 2, v___y_1563_);
lean_closure_set(v___f_1571_, 3, v___y_1564_);
v___x_1572_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_1556_, v_type_1557_, v_val_1558_, v___f_1571_, v_nondep_1560_, v_kind_1561_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
if (lean_obj_tag(v___x_1572_) == 0)
{
return v___x_1572_;
}
else
{
lean_object* v_a_1573_; lean_object* v___x_1575_; uint8_t v_isShared_1576_; uint8_t v_isSharedCheck_1580_; 
v_a_1573_ = lean_ctor_get(v___x_1572_, 0);
v_isSharedCheck_1580_ = !lean_is_exclusive(v___x_1572_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1575_ = v___x_1572_;
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
else
{
lean_inc(v_a_1573_);
lean_dec(v___x_1572_);
v___x_1575_ = lean_box(0);
v_isShared_1576_ = v_isSharedCheck_1580_;
goto v_resetjp_1574_;
}
v_resetjp_1574_:
{
lean_object* v___x_1578_; 
if (v_isShared_1576_ == 0)
{
v___x_1578_ = v___x_1575_;
goto v_reusejp_1577_;
}
else
{
lean_object* v_reuseFailAlloc_1579_; 
v_reuseFailAlloc_1579_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1579_, 0, v_a_1573_);
v___x_1578_ = v_reuseFailAlloc_1579_;
goto v_reusejp_1577_;
}
v_reusejp_1577_:
{
return v___x_1578_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg___boxed(lean_object* v_name_1581_, lean_object* v_type_1582_, lean_object* v_val_1583_, lean_object* v_k_1584_, lean_object* v_nondep_1585_, lean_object* v_kind_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
uint8_t v_nondep_boxed_1595_; uint8_t v_kind_boxed_1596_; uint8_t v___y_69591__boxed_1597_; lean_object* v_res_1598_; 
v_nondep_boxed_1595_ = lean_unbox(v_nondep_1585_);
v_kind_boxed_1596_ = lean_unbox(v_kind_1586_);
v___y_69591__boxed_1597_ = lean_unbox(v___y_1587_);
v_res_1598_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg(v_name_1581_, v_type_1582_, v_val_1583_, v_k_1584_, v_nondep_boxed_1595_, v_kind_boxed_1596_, v___y_69591__boxed_1597_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
lean_dec(v___y_1593_);
lean_dec_ref(v___y_1592_);
lean_dec(v___y_1591_);
lean_dec_ref(v___y_1590_);
lean_dec(v___y_1589_);
lean_dec_ref(v___y_1588_);
return v_res_1598_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(lean_object* v_msg_1599_){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1600_ = l_Lean_instInhabitedExpr;
v___x_1601_ = lean_panic_fn_borrowed(v___x_1600_, v_msg_1599_);
return v___x_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed(lean_object* v_fvars_1602_, lean_object* v_body_1603_, lean_object* v_x_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
uint8_t v___y_69778__boxed_1613_; lean_object* v_res_1614_; 
v___y_69778__boxed_1613_ = lean_unbox(v___y_1605_);
v_res_1614_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(v_fvars_1602_, v_body_1603_, v_x_1604_, v___y_69778__boxed_1613_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
return v_res_1614_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__0));
v___x_1619_ = l_Lean_stringToMessageData(v___x_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(lean_object* v_e_1620_, lean_object* v_type_1621_, uint8_t v_report_1622_, uint8_t v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
lean_object* v___y_1632_; lean_object* v___y_1633_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___x_1681_; 
lean_inc_ref(v_type_1621_);
v___x_1681_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_1621_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
if (lean_obj_tag(v___x_1681_) == 0)
{
lean_object* v_a_1682_; 
v_a_1682_ = lean_ctor_get(v___x_1681_, 0);
lean_inc(v_a_1682_);
lean_dec_ref_known(v___x_1681_, 1);
if (lean_obj_tag(v_a_1682_) == 0)
{
lean_object* v___x_1683_; 
v___x_1683_ = l_Lean_Expr_getAppFn(v_e_1620_);
if (lean_obj_tag(v___x_1683_) == 4)
{
lean_object* v_declName_1684_; lean_object* v___x_1685_; 
v_declName_1684_ = lean_ctor_get(v___x_1683_, 0);
lean_inc(v_declName_1684_);
lean_dec_ref_known(v___x_1683_, 2);
v___x_1685_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_1684_, v_a_1629_);
if (lean_obj_tag(v___x_1685_) == 0)
{
lean_object* v_a_1686_; 
v_a_1686_ = lean_ctor_get(v___x_1685_, 0);
lean_inc(v_a_1686_);
lean_dec_ref_known(v___x_1685_, 1);
if (lean_obj_tag(v_a_1686_) == 0)
{
v___y_1632_ = v_a_1624_;
v___y_1633_ = v_a_1625_;
v___y_1634_ = v_a_1626_;
v___y_1635_ = v_a_1627_;
v___y_1636_ = v_a_1628_;
v___y_1637_ = v_a_1629_;
goto v___jp_1631_;
}
else
{
lean_object* v_val_1687_; uint8_t v___x_1688_; 
v_val_1687_ = lean_ctor_get(v_a_1686_, 0);
lean_inc(v_val_1687_);
lean_dec_ref_known(v_a_1686_, 1);
v___x_1688_ = l_Lean_Expr_isApp(v_e_1620_);
if (v___x_1688_ == 0)
{
lean_dec(v_val_1687_);
v___y_1632_ = v_a_1624_;
v___y_1633_ = v_a_1625_;
v___y_1634_ = v_a_1626_;
v___y_1635_ = v_a_1627_;
v___y_1636_ = v_a_1628_;
v___y_1637_ = v_a_1629_;
goto v___jp_1631_;
}
else
{
uint8_t v_fromClass_1689_; 
v_fromClass_1689_ = lean_ctor_get_uint8(v_val_1687_, sizeof(void*)*3);
lean_dec(v_val_1687_);
if (v_fromClass_1689_ == 0)
{
v___y_1632_ = v_a_1624_;
v___y_1633_ = v_a_1625_;
v___y_1634_ = v_a_1626_;
v___y_1635_ = v_a_1627_;
v___y_1636_ = v_a_1628_;
v___y_1637_ = v_a_1629_;
goto v___jp_1631_;
}
else
{
lean_object* v___x_1690_; 
lean_dec_ref(v_type_1621_);
v___x_1690_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_1620_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
return v___x_1690_;
}
}
}
}
else
{
lean_object* v_a_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1698_; 
lean_dec_ref(v_type_1621_);
lean_dec_ref(v_e_1620_);
v_a_1691_ = lean_ctor_get(v___x_1685_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___x_1685_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1693_ = v___x_1685_;
v_isShared_1694_ = v_isSharedCheck_1698_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_a_1691_);
lean_dec(v___x_1685_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1698_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1696_; 
if (v_isShared_1694_ == 0)
{
v___x_1696_ = v___x_1693_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_a_1691_);
v___x_1696_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
return v___x_1696_;
}
}
}
}
else
{
lean_dec_ref(v___x_1683_);
v___y_1632_ = v_a_1624_;
v___y_1633_ = v_a_1625_;
v___y_1634_ = v_a_1626_;
v___y_1635_ = v_a_1627_;
v___y_1636_ = v_a_1628_;
v___y_1637_ = v_a_1629_;
goto v___jp_1631_;
}
}
else
{
lean_object* v_val_1699_; lean_object* v___x_1700_; 
lean_dec_ref(v_type_1621_);
v_val_1699_ = lean_ctor_get(v_a_1682_, 0);
lean_inc(v_val_1699_);
lean_dec_ref_known(v_a_1682_, 1);
v___x_1700_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_e_1620_, v_val_1699_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
return v___x_1700_;
}
}
else
{
lean_object* v_a_1701_; lean_object* v___x_1703_; uint8_t v_isShared_1704_; uint8_t v_isSharedCheck_1708_; 
lean_dec_ref(v_type_1621_);
lean_dec_ref(v_e_1620_);
v_a_1701_ = lean_ctor_get(v___x_1681_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1681_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1703_ = v___x_1681_;
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
else
{
lean_inc(v_a_1701_);
lean_dec(v___x_1681_);
v___x_1703_ = lean_box(0);
v_isShared_1704_ = v_isSharedCheck_1708_;
goto v_resetjp_1702_;
}
v_resetjp_1702_:
{
lean_object* v___x_1706_; 
if (v_isShared_1704_ == 0)
{
v___x_1706_ = v___x_1703_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_a_1701_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
return v___x_1706_;
}
}
}
v___jp_1631_:
{
if (v_report_1622_ == 0)
{
lean_object* v___x_1638_; 
lean_dec_ref(v_type_1621_);
v___x_1638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1638_, 0, v_e_1620_);
return v___x_1638_;
}
else
{
lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; 
v___x_1639_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst___closed__1);
lean_inc_ref(v_e_1620_);
v___x_1640_ = l_Lean_indentExpr(v_e_1620_);
v___x_1641_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1641_, 0, v___x_1639_);
lean_ctor_set(v___x_1641_, 1, v___x_1640_);
v___x_1642_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___closed__1);
v___x_1643_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1643_, 0, v___x_1641_);
lean_ctor_set(v___x_1643_, 1, v___x_1642_);
v___x_1644_ = l_Lean_indentExpr(v_type_1621_);
v___x_1645_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1645_, 0, v___x_1643_);
lean_ctor_set(v___x_1645_, 1, v___x_1644_);
v___x_1646_ = l_Lean_Meta_Sym_getConfig___redArg(v___y_1632_);
if (lean_obj_tag(v___x_1646_) == 0)
{
lean_object* v_a_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1672_; 
v_a_1647_ = lean_ctor_get(v___x_1646_, 0);
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1646_);
if (v_isSharedCheck_1672_ == 0)
{
v___x_1649_ = v___x_1646_;
v_isShared_1650_ = v_isSharedCheck_1672_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_a_1647_);
lean_dec(v___x_1646_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1672_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
uint8_t v_verbose_1651_; 
v_verbose_1651_ = lean_ctor_get_uint8(v_a_1647_, 0);
lean_dec(v_a_1647_);
if (v_verbose_1651_ == 0)
{
lean_object* v___x_1653_; 
lean_dec_ref_known(v___x_1645_, 2);
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 0, v_e_1620_);
v___x_1653_ = v___x_1649_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_e_1620_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
else
{
lean_object* v___x_1655_; 
lean_del_object(v___x_1649_);
v___x_1655_ = l_Lean_Meta_Sym_reportIssue(v___x_1645_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_);
if (lean_obj_tag(v___x_1655_) == 0)
{
lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1662_; 
v_isSharedCheck_1662_ = !lean_is_exclusive(v___x_1655_);
if (v_isSharedCheck_1662_ == 0)
{
lean_object* v_unused_1663_; 
v_unused_1663_ = lean_ctor_get(v___x_1655_, 0);
lean_dec(v_unused_1663_);
v___x_1657_ = v___x_1655_;
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
else
{
lean_dec(v___x_1655_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1662_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1660_; 
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 0, v_e_1620_);
v___x_1660_ = v___x_1657_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v_e_1620_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
else
{
lean_object* v_a_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1671_; 
lean_dec_ref(v_e_1620_);
v_a_1664_ = lean_ctor_get(v___x_1655_, 0);
v_isSharedCheck_1671_ = !lean_is_exclusive(v___x_1655_);
if (v_isSharedCheck_1671_ == 0)
{
v___x_1666_ = v___x_1655_;
v_isShared_1667_ = v_isSharedCheck_1671_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_a_1664_);
lean_dec(v___x_1655_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1671_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v___x_1669_; 
if (v_isShared_1667_ == 0)
{
v___x_1669_ = v___x_1666_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1670_; 
v_reuseFailAlloc_1670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1670_, 0, v_a_1664_);
v___x_1669_ = v_reuseFailAlloc_1670_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
return v___x_1669_;
}
}
}
}
}
}
else
{
lean_object* v_a_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1680_; 
lean_dec_ref_known(v___x_1645_, 2);
lean_dec_ref(v_e_1620_);
v_a_1673_ = lean_ctor_get(v___x_1646_, 0);
v_isSharedCheck_1680_ = !lean_is_exclusive(v___x_1646_);
if (v_isSharedCheck_1680_ == 0)
{
v___x_1675_ = v___x_1646_;
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_a_1673_);
lean_dec(v___x_1646_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1680_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1678_; 
if (v_isShared_1676_ == 0)
{
v___x_1678_ = v___x_1675_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_a_1673_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(lean_object* v_ofNat_1709_, lean_object* v_00_u03b1_1710_, lean_object* v_n_1711_, lean_object* v_inst_1712_, uint8_t v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; uint8_t v___x_1725_; lean_object* v___x_1726_; 
v___x_1721_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___closed__0));
v___x_1722_ = l_Lean_Expr_constLevels_x21(v_ofNat_1709_);
v___x_1723_ = l_Lean_mkConst(v___x_1721_, v___x_1722_);
v___x_1724_ = l_Lean_mkAppB(v___x_1723_, v_00_u03b1_1710_, v_n_1711_);
v___x_1725_ = 1;
v___x_1726_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_inst_1712_, v___x_1724_, v___x_1725_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(lean_object* v_e_1727_, uint8_t v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_){
_start:
{
if (v_a_1728_ == 0)
{
uint8_t v___x_1736_; lean_object* v___x_1737_; 
v___x_1736_ = 1;
v___x_1737_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_1727_, v___x_1736_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_);
return v___x_1737_;
}
else
{
lean_object* v___x_1738_; 
v___x_1738_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_1727_, v_a_1728_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_, v_a_1733_, v_a_1734_);
return v___x_1738_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(lean_object* v_e_1739_, uint8_t v_report_1740_, uint8_t v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_){
_start:
{
lean_object* v___x_1749_; 
lean_inc(v_a_1747_);
lean_inc_ref(v_a_1746_);
lean_inc(v_a_1745_);
lean_inc_ref(v_a_1744_);
lean_inc_ref(v_e_1739_);
v___x_1749_ = lean_infer_type(v_e_1739_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_);
if (lean_obj_tag(v___x_1749_) == 0)
{
lean_object* v_a_1750_; lean_object* v___x_1751_; 
v_a_1750_ = lean_ctor_get(v___x_1749_, 0);
lean_inc_n(v_a_1750_, 2);
lean_dec_ref_known(v___x_1749_, 1);
v___x_1751_ = l_Lean_Meta_isProp(v_a_1750_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_);
if (lean_obj_tag(v___x_1751_) == 0)
{
lean_object* v_a_1752_; lean_object* v___x_1754_; uint8_t v_isShared_1755_; uint8_t v_isSharedCheck_1764_; 
v_a_1752_ = lean_ctor_get(v___x_1751_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1754_ = v___x_1751_;
v_isShared_1755_ = v_isSharedCheck_1764_;
goto v_resetjp_1753_;
}
else
{
lean_inc(v_a_1752_);
lean_dec(v___x_1751_);
v___x_1754_ = lean_box(0);
v_isShared_1755_ = v_isSharedCheck_1764_;
goto v_resetjp_1753_;
}
v_resetjp_1753_:
{
if (v_a_1741_ == 0)
{
uint8_t v___x_1760_; 
v___x_1760_ = lean_unbox(v_a_1752_);
lean_dec(v_a_1752_);
if (v___x_1760_ == 0)
{
lean_del_object(v___x_1754_);
goto v___jp_1756_;
}
else
{
lean_object* v___x_1762_; 
lean_dec(v_a_1750_);
if (v_isShared_1755_ == 0)
{
lean_ctor_set(v___x_1754_, 0, v_e_1739_);
v___x_1762_ = v___x_1754_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v_e_1739_);
v___x_1762_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
return v___x_1762_;
}
}
}
else
{
lean_del_object(v___x_1754_);
lean_dec(v_a_1752_);
goto v___jp_1756_;
}
v___jp_1756_:
{
lean_object* v___x_1757_; 
v___x_1757_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v_a_1750_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_);
if (lean_obj_tag(v___x_1757_) == 0)
{
lean_object* v_a_1758_; lean_object* v___x_1759_; 
v_a_1758_ = lean_ctor_get(v___x_1757_, 0);
lean_inc(v_a_1758_);
lean_dec_ref_known(v___x_1757_, 1);
v___x_1759_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_e_1739_, v_a_1758_, v_report_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_);
return v___x_1759_;
}
else
{
lean_dec_ref(v_e_1739_);
return v___x_1757_;
}
}
}
}
else
{
lean_object* v_a_1765_; lean_object* v___x_1767_; uint8_t v_isShared_1768_; uint8_t v_isSharedCheck_1772_; 
lean_dec(v_a_1750_);
lean_dec_ref(v_e_1739_);
v_a_1765_ = lean_ctor_get(v___x_1751_, 0);
v_isSharedCheck_1772_ = !lean_is_exclusive(v___x_1751_);
if (v_isSharedCheck_1772_ == 0)
{
v___x_1767_ = v___x_1751_;
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
else
{
lean_inc(v_a_1765_);
lean_dec(v___x_1751_);
v___x_1767_ = lean_box(0);
v_isShared_1768_ = v_isSharedCheck_1772_;
goto v_resetjp_1766_;
}
v_resetjp_1766_:
{
lean_object* v___x_1770_; 
if (v_isShared_1768_ == 0)
{
v___x_1770_ = v___x_1767_;
goto v_reusejp_1769_;
}
else
{
lean_object* v_reuseFailAlloc_1771_; 
v_reuseFailAlloc_1771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1771_, 0, v_a_1765_);
v___x_1770_ = v_reuseFailAlloc_1771_;
goto v_reusejp_1769_;
}
v_reusejp_1769_:
{
return v___x_1770_;
}
}
}
}
else
{
lean_dec_ref(v_e_1739_);
return v___x_1749_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(lean_object* v_e_1773_, uint8_t v_report_1774_, uint8_t v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_){
_start:
{
if (v_a_1775_ == 0)
{
lean_object* v___x_1783_; lean_object* v_canon_1784_; lean_object* v_cache_1785_; lean_object* v___x_1786_; 
v___x_1783_ = lean_st_ref_get(v_a_1777_);
v_canon_1784_ = lean_ctor_get(v___x_1783_, 11);
lean_inc_ref(v_canon_1784_);
lean_dec(v___x_1783_);
v_cache_1785_ = lean_ctor_get(v_canon_1784_, 0);
lean_inc_ref(v_cache_1785_);
lean_dec_ref(v_canon_1784_);
v___x_1786_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_1785_, v_e_1773_);
lean_dec_ref(v_cache_1785_);
if (lean_obj_tag(v___x_1786_) == 0)
{
lean_object* v___x_1787_; 
lean_inc_ref(v_e_1773_);
v___x_1787_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_1773_, v_report_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_);
if (lean_obj_tag(v___x_1787_) == 0)
{
lean_object* v_a_1788_; lean_object* v___x_1790_; uint8_t v_isShared_1791_; uint8_t v_isSharedCheck_1828_; 
v_a_1788_ = lean_ctor_get(v___x_1787_, 0);
v_isSharedCheck_1828_ = !lean_is_exclusive(v___x_1787_);
if (v_isSharedCheck_1828_ == 0)
{
v___x_1790_ = v___x_1787_;
v_isShared_1791_ = v_isSharedCheck_1828_;
goto v_resetjp_1789_;
}
else
{
lean_inc(v_a_1788_);
lean_dec(v___x_1787_);
v___x_1790_ = lean_box(0);
v_isShared_1791_ = v_isSharedCheck_1828_;
goto v_resetjp_1789_;
}
v_resetjp_1789_:
{
lean_object* v___x_1792_; lean_object* v_canon_1793_; lean_object* v_share_1794_; lean_object* v_maxFVar_1795_; lean_object* v_proofInstInfo_1796_; lean_object* v_proofInstInfoFVar_1797_; lean_object* v_letValue_1798_; lean_object* v_inferType_1799_; lean_object* v_getLevel_1800_; lean_object* v_congrInfo_1801_; lean_object* v_defEqI_1802_; lean_object* v_extensions_1803_; lean_object* v_issues_1804_; lean_object* v_instanceOverrides_1805_; uint8_t v_debug_1806_; lean_object* v___x_1808_; uint8_t v_isShared_1809_; uint8_t v_isSharedCheck_1827_; 
v___x_1792_ = lean_st_ref_take(v_a_1777_);
v_canon_1793_ = lean_ctor_get(v___x_1792_, 11);
v_share_1794_ = lean_ctor_get(v___x_1792_, 0);
v_maxFVar_1795_ = lean_ctor_get(v___x_1792_, 1);
v_proofInstInfo_1796_ = lean_ctor_get(v___x_1792_, 2);
v_proofInstInfoFVar_1797_ = lean_ctor_get(v___x_1792_, 3);
v_letValue_1798_ = lean_ctor_get(v___x_1792_, 4);
v_inferType_1799_ = lean_ctor_get(v___x_1792_, 5);
v_getLevel_1800_ = lean_ctor_get(v___x_1792_, 6);
v_congrInfo_1801_ = lean_ctor_get(v___x_1792_, 7);
v_defEqI_1802_ = lean_ctor_get(v___x_1792_, 8);
v_extensions_1803_ = lean_ctor_get(v___x_1792_, 9);
v_issues_1804_ = lean_ctor_get(v___x_1792_, 10);
v_instanceOverrides_1805_ = lean_ctor_get(v___x_1792_, 12);
v_debug_1806_ = lean_ctor_get_uint8(v___x_1792_, sizeof(void*)*13);
v_isSharedCheck_1827_ = !lean_is_exclusive(v___x_1792_);
if (v_isSharedCheck_1827_ == 0)
{
v___x_1808_ = v___x_1792_;
v_isShared_1809_ = v_isSharedCheck_1827_;
goto v_resetjp_1807_;
}
else
{
lean_inc(v_instanceOverrides_1805_);
lean_inc(v_canon_1793_);
lean_inc(v_issues_1804_);
lean_inc(v_extensions_1803_);
lean_inc(v_defEqI_1802_);
lean_inc(v_congrInfo_1801_);
lean_inc(v_getLevel_1800_);
lean_inc(v_inferType_1799_);
lean_inc(v_letValue_1798_);
lean_inc(v_proofInstInfoFVar_1797_);
lean_inc(v_proofInstInfo_1796_);
lean_inc(v_maxFVar_1795_);
lean_inc(v_share_1794_);
lean_dec(v___x_1792_);
v___x_1808_ = lean_box(0);
v_isShared_1809_ = v_isSharedCheck_1827_;
goto v_resetjp_1807_;
}
v_resetjp_1807_:
{
lean_object* v_cache_1810_; lean_object* v_cacheInType_1811_; lean_object* v___x_1813_; uint8_t v_isShared_1814_; uint8_t v_isSharedCheck_1826_; 
v_cache_1810_ = lean_ctor_get(v_canon_1793_, 0);
v_cacheInType_1811_ = lean_ctor_get(v_canon_1793_, 1);
v_isSharedCheck_1826_ = !lean_is_exclusive(v_canon_1793_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1813_ = v_canon_1793_;
v_isShared_1814_ = v_isSharedCheck_1826_;
goto v_resetjp_1812_;
}
else
{
lean_inc(v_cacheInType_1811_);
lean_inc(v_cache_1810_);
lean_dec(v_canon_1793_);
v___x_1813_ = lean_box(0);
v_isShared_1814_ = v_isSharedCheck_1826_;
goto v_resetjp_1812_;
}
v_resetjp_1812_:
{
lean_object* v___x_1815_; lean_object* v___x_1817_; 
lean_inc(v_a_1788_);
v___x_1815_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_1810_, v_e_1773_, v_a_1788_);
if (v_isShared_1814_ == 0)
{
lean_ctor_set(v___x_1813_, 0, v___x_1815_);
v___x_1817_ = v___x_1813_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1815_);
lean_ctor_set(v_reuseFailAlloc_1825_, 1, v_cacheInType_1811_);
v___x_1817_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1819_; 
if (v_isShared_1809_ == 0)
{
lean_ctor_set(v___x_1808_, 11, v___x_1817_);
v___x_1819_ = v___x_1808_;
goto v_reusejp_1818_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v_share_1794_);
lean_ctor_set(v_reuseFailAlloc_1824_, 1, v_maxFVar_1795_);
lean_ctor_set(v_reuseFailAlloc_1824_, 2, v_proofInstInfo_1796_);
lean_ctor_set(v_reuseFailAlloc_1824_, 3, v_proofInstInfoFVar_1797_);
lean_ctor_set(v_reuseFailAlloc_1824_, 4, v_letValue_1798_);
lean_ctor_set(v_reuseFailAlloc_1824_, 5, v_inferType_1799_);
lean_ctor_set(v_reuseFailAlloc_1824_, 6, v_getLevel_1800_);
lean_ctor_set(v_reuseFailAlloc_1824_, 7, v_congrInfo_1801_);
lean_ctor_set(v_reuseFailAlloc_1824_, 8, v_defEqI_1802_);
lean_ctor_set(v_reuseFailAlloc_1824_, 9, v_extensions_1803_);
lean_ctor_set(v_reuseFailAlloc_1824_, 10, v_issues_1804_);
lean_ctor_set(v_reuseFailAlloc_1824_, 11, v___x_1817_);
lean_ctor_set(v_reuseFailAlloc_1824_, 12, v_instanceOverrides_1805_);
lean_ctor_set_uint8(v_reuseFailAlloc_1824_, sizeof(void*)*13, v_debug_1806_);
v___x_1819_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1818_;
}
v_reusejp_1818_:
{
lean_object* v___x_1820_; lean_object* v___x_1822_; 
v___x_1820_ = lean_st_ref_put(v_a_1777_, v___x_1819_);
if (v_isShared_1791_ == 0)
{
v___x_1822_ = v___x_1790_;
goto v_reusejp_1821_;
}
else
{
lean_object* v_reuseFailAlloc_1823_; 
v_reuseFailAlloc_1823_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1823_, 0, v_a_1788_);
v___x_1822_ = v_reuseFailAlloc_1823_;
goto v_reusejp_1821_;
}
v_reusejp_1821_:
{
return v___x_1822_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_1773_);
return v___x_1787_;
}
}
else
{
lean_object* v_val_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1836_; 
lean_dec_ref(v_e_1773_);
v_val_1829_ = lean_ctor_get(v___x_1786_, 0);
v_isSharedCheck_1836_ = !lean_is_exclusive(v___x_1786_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1831_ = v___x_1786_;
v_isShared_1832_ = v_isSharedCheck_1836_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_val_1829_);
lean_dec(v___x_1786_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1836_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
lean_object* v___x_1834_; 
if (v_isShared_1832_ == 0)
{
lean_ctor_set_tag(v___x_1831_, 0);
v___x_1834_ = v___x_1831_;
goto v_reusejp_1833_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_val_1829_);
v___x_1834_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1833_;
}
v_reusejp_1833_:
{
return v___x_1834_;
}
}
}
}
else
{
lean_object* v___x_1837_; lean_object* v_canon_1838_; lean_object* v_cacheInType_1839_; lean_object* v___x_1840_; 
v___x_1837_ = lean_st_ref_get(v_a_1777_);
v_canon_1838_ = lean_ctor_get(v___x_1837_, 11);
lean_inc_ref(v_canon_1838_);
lean_dec(v___x_1837_);
v_cacheInType_1839_ = lean_ctor_get(v_canon_1838_, 1);
lean_inc_ref(v_cacheInType_1839_);
lean_dec_ref(v_canon_1838_);
v___x_1840_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_1839_, v_e_1773_);
lean_dec_ref(v_cacheInType_1839_);
if (lean_obj_tag(v___x_1840_) == 0)
{
lean_object* v___x_1841_; 
lean_inc_ref(v_e_1773_);
v___x_1841_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_1773_, v_report_1774_, v_a_1775_, v_a_1776_, v_a_1777_, v_a_1778_, v_a_1779_, v_a_1780_, v_a_1781_);
if (lean_obj_tag(v___x_1841_) == 0)
{
lean_object* v_a_1842_; lean_object* v___x_1844_; uint8_t v_isShared_1845_; uint8_t v_isSharedCheck_1882_; 
v_a_1842_ = lean_ctor_get(v___x_1841_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1841_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1844_ = v___x_1841_;
v_isShared_1845_ = v_isSharedCheck_1882_;
goto v_resetjp_1843_;
}
else
{
lean_inc(v_a_1842_);
lean_dec(v___x_1841_);
v___x_1844_ = lean_box(0);
v_isShared_1845_ = v_isSharedCheck_1882_;
goto v_resetjp_1843_;
}
v_resetjp_1843_:
{
lean_object* v___x_1846_; lean_object* v_canon_1847_; lean_object* v_share_1848_; lean_object* v_maxFVar_1849_; lean_object* v_proofInstInfo_1850_; lean_object* v_proofInstInfoFVar_1851_; lean_object* v_letValue_1852_; lean_object* v_inferType_1853_; lean_object* v_getLevel_1854_; lean_object* v_congrInfo_1855_; lean_object* v_defEqI_1856_; lean_object* v_extensions_1857_; lean_object* v_issues_1858_; lean_object* v_instanceOverrides_1859_; uint8_t v_debug_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1881_; 
v___x_1846_ = lean_st_ref_take(v_a_1777_);
v_canon_1847_ = lean_ctor_get(v___x_1846_, 11);
v_share_1848_ = lean_ctor_get(v___x_1846_, 0);
v_maxFVar_1849_ = lean_ctor_get(v___x_1846_, 1);
v_proofInstInfo_1850_ = lean_ctor_get(v___x_1846_, 2);
v_proofInstInfoFVar_1851_ = lean_ctor_get(v___x_1846_, 3);
v_letValue_1852_ = lean_ctor_get(v___x_1846_, 4);
v_inferType_1853_ = lean_ctor_get(v___x_1846_, 5);
v_getLevel_1854_ = lean_ctor_get(v___x_1846_, 6);
v_congrInfo_1855_ = lean_ctor_get(v___x_1846_, 7);
v_defEqI_1856_ = lean_ctor_get(v___x_1846_, 8);
v_extensions_1857_ = lean_ctor_get(v___x_1846_, 9);
v_issues_1858_ = lean_ctor_get(v___x_1846_, 10);
v_instanceOverrides_1859_ = lean_ctor_get(v___x_1846_, 12);
v_debug_1860_ = lean_ctor_get_uint8(v___x_1846_, sizeof(void*)*13);
v_isSharedCheck_1881_ = !lean_is_exclusive(v___x_1846_);
if (v_isSharedCheck_1881_ == 0)
{
v___x_1862_ = v___x_1846_;
v_isShared_1863_ = v_isSharedCheck_1881_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_instanceOverrides_1859_);
lean_inc(v_canon_1847_);
lean_inc(v_issues_1858_);
lean_inc(v_extensions_1857_);
lean_inc(v_defEqI_1856_);
lean_inc(v_congrInfo_1855_);
lean_inc(v_getLevel_1854_);
lean_inc(v_inferType_1853_);
lean_inc(v_letValue_1852_);
lean_inc(v_proofInstInfoFVar_1851_);
lean_inc(v_proofInstInfo_1850_);
lean_inc(v_maxFVar_1849_);
lean_inc(v_share_1848_);
lean_dec(v___x_1846_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1881_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v_cache_1864_; lean_object* v_cacheInType_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1880_; 
v_cache_1864_ = lean_ctor_get(v_canon_1847_, 0);
v_cacheInType_1865_ = lean_ctor_get(v_canon_1847_, 1);
v_isSharedCheck_1880_ = !lean_is_exclusive(v_canon_1847_);
if (v_isSharedCheck_1880_ == 0)
{
v___x_1867_ = v_canon_1847_;
v_isShared_1868_ = v_isSharedCheck_1880_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_cacheInType_1865_);
lean_inc(v_cache_1864_);
lean_dec(v_canon_1847_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1880_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
lean_object* v___x_1869_; lean_object* v___x_1871_; 
lean_inc(v_a_1842_);
v___x_1869_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_1865_, v_e_1773_, v_a_1842_);
if (v_isShared_1868_ == 0)
{
lean_ctor_set(v___x_1867_, 1, v___x_1869_);
v___x_1871_ = v___x_1867_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_cache_1864_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
lean_object* v___x_1873_; 
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 11, v___x_1871_);
v___x_1873_ = v___x_1862_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v_share_1848_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v_maxFVar_1849_);
lean_ctor_set(v_reuseFailAlloc_1878_, 2, v_proofInstInfo_1850_);
lean_ctor_set(v_reuseFailAlloc_1878_, 3, v_proofInstInfoFVar_1851_);
lean_ctor_set(v_reuseFailAlloc_1878_, 4, v_letValue_1852_);
lean_ctor_set(v_reuseFailAlloc_1878_, 5, v_inferType_1853_);
lean_ctor_set(v_reuseFailAlloc_1878_, 6, v_getLevel_1854_);
lean_ctor_set(v_reuseFailAlloc_1878_, 7, v_congrInfo_1855_);
lean_ctor_set(v_reuseFailAlloc_1878_, 8, v_defEqI_1856_);
lean_ctor_set(v_reuseFailAlloc_1878_, 9, v_extensions_1857_);
lean_ctor_set(v_reuseFailAlloc_1878_, 10, v_issues_1858_);
lean_ctor_set(v_reuseFailAlloc_1878_, 11, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1878_, 12, v_instanceOverrides_1859_);
lean_ctor_set_uint8(v_reuseFailAlloc_1878_, sizeof(void*)*13, v_debug_1860_);
v___x_1873_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1876_; 
v___x_1874_ = lean_st_ref_put(v_a_1777_, v___x_1873_);
if (v_isShared_1845_ == 0)
{
v___x_1876_ = v___x_1844_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_a_1842_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_1773_);
return v___x_1841_;
}
}
else
{
lean_object* v_val_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1890_; 
lean_dec_ref(v_e_1773_);
v_val_1883_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1890_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1890_ == 0)
{
v___x_1885_ = v___x_1840_;
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_val_1883_);
lean_dec(v___x_1840_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
if (v_isShared_1886_ == 0)
{
lean_ctor_set_tag(v___x_1885_, 0);
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_val_1883_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2(void){
_start:
{
lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; 
v___x_1905_ = lean_box(0);
v___x_1906_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__1));
v___x_1907_ = l_Lean_mkConst(v___x_1906_, v___x_1905_);
return v___x_1907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(lean_object* v_g_1908_, lean_object* v_prop_1909_, lean_object* v_inst_1910_, lean_object* v_e_1911_, uint8_t v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_){
_start:
{
lean_object* v___x_1920_; 
lean_inc_ref(v_prop_1909_);
v___x_1920_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_1909_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_obj_tag(v___x_1920_) == 0)
{
lean_object* v_a_1921_; lean_object* v___x_1923_; uint8_t v_isShared_1924_; uint8_t v_isSharedCheck_1963_; 
v_a_1921_ = lean_ctor_get(v___x_1920_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1963_ == 0)
{
v___x_1923_ = v___x_1920_;
v_isShared_1924_ = v_isSharedCheck_1963_;
goto v_resetjp_1922_;
}
else
{
lean_inc(v_a_1921_);
lean_dec(v___x_1920_);
v___x_1923_ = lean_box(0);
v_isShared_1924_ = v_isSharedCheck_1963_;
goto v_resetjp_1922_;
}
v_resetjp_1922_:
{
lean_object* v___y_1926_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___closed__2);
lean_inc(v_a_1921_);
v___x_1932_ = l_Lean_Expr_app___override(v___x_1931_, v_a_1921_);
if (v_a_1912_ == 0)
{
lean_object* v___x_1933_; 
v___x_1933_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1932_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_obj_tag(v___x_1933_) == 0)
{
lean_object* v_a_1934_; lean_object* v___y_1936_; 
v_a_1934_ = lean_ctor_get(v___x_1933_, 0);
lean_inc(v_a_1934_);
lean_dec_ref_known(v___x_1933_, 1);
if (lean_obj_tag(v_a_1934_) == 0)
{
lean_inc_ref(v_inst_1910_);
v___y_1936_ = v_inst_1910_;
goto v___jp_1935_;
}
else
{
lean_object* v_val_1952_; 
v_val_1952_ = lean_ctor_get(v_a_1934_, 0);
lean_inc(v_val_1952_);
lean_dec_ref_known(v_a_1934_, 1);
v___y_1936_ = v_val_1952_;
goto v___jp_1935_;
}
v___jp_1935_:
{
lean_object* v___x_1937_; 
lean_inc_ref(v_inst_1910_);
v___x_1937_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_checkDefEqInst(v_inst_1910_, v___y_1936_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
if (lean_obj_tag(v___x_1937_) == 0)
{
lean_object* v_a_1938_; lean_object* v___x_1940_; uint8_t v_isShared_1941_; uint8_t v_isSharedCheck_1951_; 
v_a_1938_ = lean_ctor_get(v___x_1937_, 0);
v_isSharedCheck_1951_ = !lean_is_exclusive(v___x_1937_);
if (v_isSharedCheck_1951_ == 0)
{
v___x_1940_ = v___x_1937_;
v_isShared_1941_ = v_isSharedCheck_1951_;
goto v_resetjp_1939_;
}
else
{
lean_inc(v_a_1938_);
lean_dec(v___x_1937_);
v___x_1940_ = lean_box(0);
v_isShared_1941_ = v_isSharedCheck_1951_;
goto v_resetjp_1939_;
}
v_resetjp_1939_:
{
size_t v___x_1942_; size_t v___x_1943_; uint8_t v___x_1944_; 
v___x_1942_ = lean_ptr_addr(v_prop_1909_);
lean_dec_ref(v_prop_1909_);
v___x_1943_ = lean_ptr_addr(v_a_1921_);
v___x_1944_ = lean_usize_dec_eq(v___x_1942_, v___x_1943_);
if (v___x_1944_ == 0)
{
lean_del_object(v___x_1940_);
lean_dec_ref(v_e_1911_);
lean_dec_ref(v_inst_1910_);
v___y_1926_ = v_a_1938_;
goto v___jp_1925_;
}
else
{
size_t v___x_1945_; size_t v___x_1946_; uint8_t v___x_1947_; 
v___x_1945_ = lean_ptr_addr(v_inst_1910_);
lean_dec_ref(v_inst_1910_);
v___x_1946_ = lean_ptr_addr(v_a_1938_);
v___x_1947_ = lean_usize_dec_eq(v___x_1945_, v___x_1946_);
if (v___x_1947_ == 0)
{
lean_del_object(v___x_1940_);
lean_dec_ref(v_e_1911_);
v___y_1926_ = v_a_1938_;
goto v___jp_1925_;
}
else
{
lean_object* v___x_1949_; 
lean_dec(v_a_1938_);
lean_del_object(v___x_1923_);
lean_dec(v_a_1921_);
lean_dec_ref(v_g_1908_);
if (v_isShared_1941_ == 0)
{
lean_ctor_set(v___x_1940_, 0, v_e_1911_);
v___x_1949_ = v___x_1940_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1950_; 
v_reuseFailAlloc_1950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1950_, 0, v_e_1911_);
v___x_1949_ = v_reuseFailAlloc_1950_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
return v___x_1949_;
}
}
}
}
}
else
{
lean_del_object(v___x_1923_);
lean_dec(v_a_1921_);
lean_dec_ref(v_e_1911_);
lean_dec_ref(v_inst_1910_);
lean_dec_ref(v_prop_1909_);
lean_dec_ref(v_g_1908_);
return v___x_1937_;
}
}
}
else
{
lean_object* v_a_1953_; lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1960_; 
lean_del_object(v___x_1923_);
lean_dec(v_a_1921_);
lean_dec_ref(v_e_1911_);
lean_dec_ref(v_inst_1910_);
lean_dec_ref(v_prop_1909_);
lean_dec_ref(v_g_1908_);
v_a_1953_ = lean_ctor_get(v___x_1933_, 0);
v_isSharedCheck_1960_ = !lean_is_exclusive(v___x_1933_);
if (v_isSharedCheck_1960_ == 0)
{
v___x_1955_ = v___x_1933_;
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
else
{
lean_inc(v_a_1953_);
lean_dec(v___x_1933_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1960_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
lean_object* v___x_1958_; 
if (v_isShared_1956_ == 0)
{
v___x_1958_ = v___x_1955_;
goto v_reusejp_1957_;
}
else
{
lean_object* v_reuseFailAlloc_1959_; 
v_reuseFailAlloc_1959_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1959_, 0, v_a_1953_);
v___x_1958_ = v_reuseFailAlloc_1959_;
goto v_reusejp_1957_;
}
v_reusejp_1957_:
{
return v___x_1958_;
}
}
}
}
else
{
uint8_t v___x_1961_; lean_object* v___x_1962_; 
lean_del_object(v___x_1923_);
lean_dec(v_a_1921_);
lean_dec_ref(v_e_1911_);
lean_dec_ref(v_prop_1909_);
lean_dec_ref(v_g_1908_);
v___x_1961_ = 0;
v___x_1962_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_inst_1910_, v___x_1932_, v___x_1961_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_);
return v___x_1962_;
}
v___jp_1925_:
{
lean_object* v___x_1927_; lean_object* v___x_1929_; 
v___x_1927_ = l_Lean_mkAppB(v_g_1908_, v_a_1921_, v___y_1926_);
if (v_isShared_1924_ == 0)
{
lean_ctor_set(v___x_1923_, 0, v___x_1927_);
v___x_1929_ = v___x_1923_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1930_; 
v_reuseFailAlloc_1930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1930_, 0, v___x_1927_);
v___x_1929_ = v_reuseFailAlloc_1930_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
return v___x_1929_;
}
}
}
}
else
{
lean_dec_ref(v_e_1911_);
lean_dec_ref(v_inst_1910_);
lean_dec_ref(v_prop_1909_);
lean_dec_ref(v_g_1908_);
return v___x_1920_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(lean_object* v_g_1964_, lean_object* v_prop_1965_, lean_object* v_h_1966_, lean_object* v_e_1967_, uint8_t v_a_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_){
_start:
{
if (v_a_1968_ == 0)
{
lean_object* v___x_1976_; lean_object* v_canon_1977_; lean_object* v_cache_1978_; lean_object* v___x_1979_; 
v___x_1976_ = lean_st_ref_get(v_a_1970_);
v_canon_1977_ = lean_ctor_get(v___x_1976_, 11);
lean_inc_ref(v_canon_1977_);
lean_dec(v___x_1976_);
v_cache_1978_ = lean_ctor_get(v_canon_1977_, 0);
lean_inc_ref(v_cache_1978_);
lean_dec_ref(v_canon_1977_);
v___x_1979_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_1978_, v_e_1967_);
lean_dec_ref(v_cache_1978_);
if (lean_obj_tag(v___x_1979_) == 0)
{
lean_object* v___x_1980_; 
lean_inc_ref(v_e_1967_);
v___x_1980_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_1964_, v_prop_1965_, v_h_1966_, v_e_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_);
if (lean_obj_tag(v___x_1980_) == 0)
{
lean_object* v_a_1981_; lean_object* v___x_1983_; uint8_t v_isShared_1984_; uint8_t v_isSharedCheck_2021_; 
v_a_1981_ = lean_ctor_get(v___x_1980_, 0);
v_isSharedCheck_2021_ = !lean_is_exclusive(v___x_1980_);
if (v_isSharedCheck_2021_ == 0)
{
v___x_1983_ = v___x_1980_;
v_isShared_1984_ = v_isSharedCheck_2021_;
goto v_resetjp_1982_;
}
else
{
lean_inc(v_a_1981_);
lean_dec(v___x_1980_);
v___x_1983_ = lean_box(0);
v_isShared_1984_ = v_isSharedCheck_2021_;
goto v_resetjp_1982_;
}
v_resetjp_1982_:
{
lean_object* v___x_1985_; lean_object* v_canon_1986_; lean_object* v_share_1987_; lean_object* v_maxFVar_1988_; lean_object* v_proofInstInfo_1989_; lean_object* v_proofInstInfoFVar_1990_; lean_object* v_letValue_1991_; lean_object* v_inferType_1992_; lean_object* v_getLevel_1993_; lean_object* v_congrInfo_1994_; lean_object* v_defEqI_1995_; lean_object* v_extensions_1996_; lean_object* v_issues_1997_; lean_object* v_instanceOverrides_1998_; uint8_t v_debug_1999_; lean_object* v___x_2001_; uint8_t v_isShared_2002_; uint8_t v_isSharedCheck_2020_; 
v___x_1985_ = lean_st_ref_take(v_a_1970_);
v_canon_1986_ = lean_ctor_get(v___x_1985_, 11);
v_share_1987_ = lean_ctor_get(v___x_1985_, 0);
v_maxFVar_1988_ = lean_ctor_get(v___x_1985_, 1);
v_proofInstInfo_1989_ = lean_ctor_get(v___x_1985_, 2);
v_proofInstInfoFVar_1990_ = lean_ctor_get(v___x_1985_, 3);
v_letValue_1991_ = lean_ctor_get(v___x_1985_, 4);
v_inferType_1992_ = lean_ctor_get(v___x_1985_, 5);
v_getLevel_1993_ = lean_ctor_get(v___x_1985_, 6);
v_congrInfo_1994_ = lean_ctor_get(v___x_1985_, 7);
v_defEqI_1995_ = lean_ctor_get(v___x_1985_, 8);
v_extensions_1996_ = lean_ctor_get(v___x_1985_, 9);
v_issues_1997_ = lean_ctor_get(v___x_1985_, 10);
v_instanceOverrides_1998_ = lean_ctor_get(v___x_1985_, 12);
v_debug_1999_ = lean_ctor_get_uint8(v___x_1985_, sizeof(void*)*13);
v_isSharedCheck_2020_ = !lean_is_exclusive(v___x_1985_);
if (v_isSharedCheck_2020_ == 0)
{
v___x_2001_ = v___x_1985_;
v_isShared_2002_ = v_isSharedCheck_2020_;
goto v_resetjp_2000_;
}
else
{
lean_inc(v_instanceOverrides_1998_);
lean_inc(v_canon_1986_);
lean_inc(v_issues_1997_);
lean_inc(v_extensions_1996_);
lean_inc(v_defEqI_1995_);
lean_inc(v_congrInfo_1994_);
lean_inc(v_getLevel_1993_);
lean_inc(v_inferType_1992_);
lean_inc(v_letValue_1991_);
lean_inc(v_proofInstInfoFVar_1990_);
lean_inc(v_proofInstInfo_1989_);
lean_inc(v_maxFVar_1988_);
lean_inc(v_share_1987_);
lean_dec(v___x_1985_);
v___x_2001_ = lean_box(0);
v_isShared_2002_ = v_isSharedCheck_2020_;
goto v_resetjp_2000_;
}
v_resetjp_2000_:
{
lean_object* v_cache_2003_; lean_object* v_cacheInType_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2019_; 
v_cache_2003_ = lean_ctor_get(v_canon_1986_, 0);
v_cacheInType_2004_ = lean_ctor_get(v_canon_1986_, 1);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_canon_1986_);
if (v_isSharedCheck_2019_ == 0)
{
v___x_2006_ = v_canon_1986_;
v_isShared_2007_ = v_isSharedCheck_2019_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_cacheInType_2004_);
lean_inc(v_cache_2003_);
lean_dec(v_canon_1986_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2019_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2008_; lean_object* v___x_2010_; 
lean_inc(v_a_1981_);
v___x_2008_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2003_, v_e_1967_, v_a_1981_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 0, v___x_2008_);
v___x_2010_ = v___x_2006_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v___x_2008_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_cacheInType_2004_);
v___x_2010_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
lean_object* v___x_2012_; 
if (v_isShared_2002_ == 0)
{
lean_ctor_set(v___x_2001_, 11, v___x_2010_);
v___x_2012_ = v___x_2001_;
goto v_reusejp_2011_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v_share_1987_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_maxFVar_1988_);
lean_ctor_set(v_reuseFailAlloc_2017_, 2, v_proofInstInfo_1989_);
lean_ctor_set(v_reuseFailAlloc_2017_, 3, v_proofInstInfoFVar_1990_);
lean_ctor_set(v_reuseFailAlloc_2017_, 4, v_letValue_1991_);
lean_ctor_set(v_reuseFailAlloc_2017_, 5, v_inferType_1992_);
lean_ctor_set(v_reuseFailAlloc_2017_, 6, v_getLevel_1993_);
lean_ctor_set(v_reuseFailAlloc_2017_, 7, v_congrInfo_1994_);
lean_ctor_set(v_reuseFailAlloc_2017_, 8, v_defEqI_1995_);
lean_ctor_set(v_reuseFailAlloc_2017_, 9, v_extensions_1996_);
lean_ctor_set(v_reuseFailAlloc_2017_, 10, v_issues_1997_);
lean_ctor_set(v_reuseFailAlloc_2017_, 11, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2017_, 12, v_instanceOverrides_1998_);
lean_ctor_set_uint8(v_reuseFailAlloc_2017_, sizeof(void*)*13, v_debug_1999_);
v___x_2012_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2011_;
}
v_reusejp_2011_:
{
lean_object* v___x_2013_; lean_object* v___x_2015_; 
v___x_2013_ = lean_st_ref_put(v_a_1970_, v___x_2012_);
if (v_isShared_1984_ == 0)
{
v___x_2015_ = v___x_1983_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_a_1981_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_1967_);
return v___x_1980_;
}
}
else
{
lean_object* v_val_2022_; lean_object* v___x_2024_; uint8_t v_isShared_2025_; uint8_t v_isSharedCheck_2029_; 
lean_dec_ref(v_e_1967_);
lean_dec_ref(v_h_1966_);
lean_dec_ref(v_prop_1965_);
lean_dec_ref(v_g_1964_);
v_val_2022_ = lean_ctor_get(v___x_1979_, 0);
v_isSharedCheck_2029_ = !lean_is_exclusive(v___x_1979_);
if (v_isSharedCheck_2029_ == 0)
{
v___x_2024_ = v___x_1979_;
v_isShared_2025_ = v_isSharedCheck_2029_;
goto v_resetjp_2023_;
}
else
{
lean_inc(v_val_2022_);
lean_dec(v___x_1979_);
v___x_2024_ = lean_box(0);
v_isShared_2025_ = v_isSharedCheck_2029_;
goto v_resetjp_2023_;
}
v_resetjp_2023_:
{
lean_object* v___x_2027_; 
if (v_isShared_2025_ == 0)
{
lean_ctor_set_tag(v___x_2024_, 0);
v___x_2027_ = v___x_2024_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2028_; 
v_reuseFailAlloc_2028_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2028_, 0, v_val_2022_);
v___x_2027_ = v_reuseFailAlloc_2028_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
return v___x_2027_;
}
}
}
}
else
{
lean_object* v___x_2030_; lean_object* v_canon_2031_; lean_object* v_cacheInType_2032_; lean_object* v___x_2033_; 
v___x_2030_ = lean_st_ref_get(v_a_1970_);
v_canon_2031_ = lean_ctor_get(v___x_2030_, 11);
lean_inc_ref(v_canon_2031_);
lean_dec(v___x_2030_);
v_cacheInType_2032_ = lean_ctor_get(v_canon_2031_, 1);
lean_inc_ref(v_cacheInType_2032_);
lean_dec_ref(v_canon_2031_);
v___x_2033_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2032_, v_e_1967_);
lean_dec_ref(v_cacheInType_2032_);
if (lean_obj_tag(v___x_2033_) == 0)
{
lean_object* v___x_2034_; 
lean_inc_ref(v_e_1967_);
v___x_2034_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_1964_, v_prop_1965_, v_h_1966_, v_e_1967_, v_a_1968_, v_a_1969_, v_a_1970_, v_a_1971_, v_a_1972_, v_a_1973_, v_a_1974_);
if (lean_obj_tag(v___x_2034_) == 0)
{
lean_object* v_a_2035_; lean_object* v___x_2037_; uint8_t v_isShared_2038_; uint8_t v_isSharedCheck_2075_; 
v_a_2035_ = lean_ctor_get(v___x_2034_, 0);
v_isSharedCheck_2075_ = !lean_is_exclusive(v___x_2034_);
if (v_isSharedCheck_2075_ == 0)
{
v___x_2037_ = v___x_2034_;
v_isShared_2038_ = v_isSharedCheck_2075_;
goto v_resetjp_2036_;
}
else
{
lean_inc(v_a_2035_);
lean_dec(v___x_2034_);
v___x_2037_ = lean_box(0);
v_isShared_2038_ = v_isSharedCheck_2075_;
goto v_resetjp_2036_;
}
v_resetjp_2036_:
{
lean_object* v___x_2039_; lean_object* v_canon_2040_; lean_object* v_share_2041_; lean_object* v_maxFVar_2042_; lean_object* v_proofInstInfo_2043_; lean_object* v_proofInstInfoFVar_2044_; lean_object* v_letValue_2045_; lean_object* v_inferType_2046_; lean_object* v_getLevel_2047_; lean_object* v_congrInfo_2048_; lean_object* v_defEqI_2049_; lean_object* v_extensions_2050_; lean_object* v_issues_2051_; lean_object* v_instanceOverrides_2052_; uint8_t v_debug_2053_; lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2074_; 
v___x_2039_ = lean_st_ref_take(v_a_1970_);
v_canon_2040_ = lean_ctor_get(v___x_2039_, 11);
v_share_2041_ = lean_ctor_get(v___x_2039_, 0);
v_maxFVar_2042_ = lean_ctor_get(v___x_2039_, 1);
v_proofInstInfo_2043_ = lean_ctor_get(v___x_2039_, 2);
v_proofInstInfoFVar_2044_ = lean_ctor_get(v___x_2039_, 3);
v_letValue_2045_ = lean_ctor_get(v___x_2039_, 4);
v_inferType_2046_ = lean_ctor_get(v___x_2039_, 5);
v_getLevel_2047_ = lean_ctor_get(v___x_2039_, 6);
v_congrInfo_2048_ = lean_ctor_get(v___x_2039_, 7);
v_defEqI_2049_ = lean_ctor_get(v___x_2039_, 8);
v_extensions_2050_ = lean_ctor_get(v___x_2039_, 9);
v_issues_2051_ = lean_ctor_get(v___x_2039_, 10);
v_instanceOverrides_2052_ = lean_ctor_get(v___x_2039_, 12);
v_debug_2053_ = lean_ctor_get_uint8(v___x_2039_, sizeof(void*)*13);
v_isSharedCheck_2074_ = !lean_is_exclusive(v___x_2039_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2055_ = v___x_2039_;
v_isShared_2056_ = v_isSharedCheck_2074_;
goto v_resetjp_2054_;
}
else
{
lean_inc(v_instanceOverrides_2052_);
lean_inc(v_canon_2040_);
lean_inc(v_issues_2051_);
lean_inc(v_extensions_2050_);
lean_inc(v_defEqI_2049_);
lean_inc(v_congrInfo_2048_);
lean_inc(v_getLevel_2047_);
lean_inc(v_inferType_2046_);
lean_inc(v_letValue_2045_);
lean_inc(v_proofInstInfoFVar_2044_);
lean_inc(v_proofInstInfo_2043_);
lean_inc(v_maxFVar_2042_);
lean_inc(v_share_2041_);
lean_dec(v___x_2039_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2074_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v_cache_2057_; lean_object* v_cacheInType_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2073_; 
v_cache_2057_ = lean_ctor_get(v_canon_2040_, 0);
v_cacheInType_2058_ = lean_ctor_get(v_canon_2040_, 1);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_canon_2040_);
if (v_isSharedCheck_2073_ == 0)
{
v___x_2060_ = v_canon_2040_;
v_isShared_2061_ = v_isSharedCheck_2073_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_cacheInType_2058_);
lean_inc(v_cache_2057_);
lean_dec(v_canon_2040_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2073_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v___x_2062_; lean_object* v___x_2064_; 
lean_inc(v_a_2035_);
v___x_2062_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2058_, v_e_1967_, v_a_2035_);
if (v_isShared_2061_ == 0)
{
lean_ctor_set(v___x_2060_, 1, v___x_2062_);
v___x_2064_ = v___x_2060_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_cache_2057_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v___x_2062_);
v___x_2064_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
lean_object* v___x_2066_; 
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 11, v___x_2064_);
v___x_2066_ = v___x_2055_;
goto v_reusejp_2065_;
}
else
{
lean_object* v_reuseFailAlloc_2071_; 
v_reuseFailAlloc_2071_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2071_, 0, v_share_2041_);
lean_ctor_set(v_reuseFailAlloc_2071_, 1, v_maxFVar_2042_);
lean_ctor_set(v_reuseFailAlloc_2071_, 2, v_proofInstInfo_2043_);
lean_ctor_set(v_reuseFailAlloc_2071_, 3, v_proofInstInfoFVar_2044_);
lean_ctor_set(v_reuseFailAlloc_2071_, 4, v_letValue_2045_);
lean_ctor_set(v_reuseFailAlloc_2071_, 5, v_inferType_2046_);
lean_ctor_set(v_reuseFailAlloc_2071_, 6, v_getLevel_2047_);
lean_ctor_set(v_reuseFailAlloc_2071_, 7, v_congrInfo_2048_);
lean_ctor_set(v_reuseFailAlloc_2071_, 8, v_defEqI_2049_);
lean_ctor_set(v_reuseFailAlloc_2071_, 9, v_extensions_2050_);
lean_ctor_set(v_reuseFailAlloc_2071_, 10, v_issues_2051_);
lean_ctor_set(v_reuseFailAlloc_2071_, 11, v___x_2064_);
lean_ctor_set(v_reuseFailAlloc_2071_, 12, v_instanceOverrides_2052_);
lean_ctor_set_uint8(v_reuseFailAlloc_2071_, sizeof(void*)*13, v_debug_2053_);
v___x_2066_ = v_reuseFailAlloc_2071_;
goto v_reusejp_2065_;
}
v_reusejp_2065_:
{
lean_object* v___x_2067_; lean_object* v___x_2069_; 
v___x_2067_ = lean_st_ref_put(v_a_1970_, v___x_2066_);
if (v_isShared_2038_ == 0)
{
v___x_2069_ = v___x_2037_;
goto v_reusejp_2068_;
}
else
{
lean_object* v_reuseFailAlloc_2070_; 
v_reuseFailAlloc_2070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2070_, 0, v_a_2035_);
v___x_2069_ = v_reuseFailAlloc_2070_;
goto v_reusejp_2068_;
}
v_reusejp_2068_:
{
return v___x_2069_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_1967_);
return v___x_2034_;
}
}
else
{
lean_object* v_val_2076_; lean_object* v___x_2078_; uint8_t v_isShared_2079_; uint8_t v_isSharedCheck_2083_; 
lean_dec_ref(v_e_1967_);
lean_dec_ref(v_h_1966_);
lean_dec_ref(v_prop_1965_);
lean_dec_ref(v_g_1964_);
v_val_2076_ = lean_ctor_get(v___x_2033_, 0);
v_isSharedCheck_2083_ = !lean_is_exclusive(v___x_2033_);
if (v_isSharedCheck_2083_ == 0)
{
v___x_2078_ = v___x_2033_;
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
else
{
lean_inc(v_val_2076_);
lean_dec(v___x_2033_);
v___x_2078_ = lean_box(0);
v_isShared_2079_ = v_isSharedCheck_2083_;
goto v_resetjp_2077_;
}
v_resetjp_2077_:
{
lean_object* v___x_2081_; 
if (v_isShared_2079_ == 0)
{
lean_ctor_set_tag(v___x_2078_, 0);
v___x_2081_ = v___x_2078_;
goto v_reusejp_2080_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v_val_2076_);
v___x_2081_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2080_;
}
v_reusejp_2080_:
{
return v___x_2081_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(lean_object* v_g_2084_, lean_object* v_prop_2085_, lean_object* v_h_2086_, lean_object* v_e_2087_, uint8_t v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_, lean_object* v_a_2093_, lean_object* v_a_2094_){
_start:
{
lean_object* v_a_2097_; 
if (v_a_2088_ == 0)
{
lean_object* v___x_2132_; lean_object* v_canon_2133_; lean_object* v_cache_2134_; lean_object* v___x_2135_; 
v___x_2132_ = lean_st_ref_get(v_a_2090_);
v_canon_2133_ = lean_ctor_get(v___x_2132_, 11);
lean_inc_ref(v_canon_2133_);
lean_dec(v___x_2132_);
v_cache_2134_ = lean_ctor_get(v_canon_2133_, 0);
lean_inc_ref(v_cache_2134_);
lean_dec_ref(v_canon_2133_);
v___x_2135_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_2134_, v_e_2087_);
lean_dec_ref(v_cache_2134_);
if (lean_obj_tag(v___x_2135_) == 0)
{
lean_object* v___x_2136_; 
lean_inc_ref(v_prop_2085_);
v___x_2136_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_2085_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
if (lean_obj_tag(v___x_2136_) == 0)
{
lean_object* v_a_2137_; lean_object* v___x_2138_; 
v_a_2137_ = lean_ctor_get(v___x_2136_, 0);
lean_inc_n(v_a_2137_, 2);
lean_dec_ref_known(v___x_2136_, 1);
v___x_2138_ = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_a_2137_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
if (lean_obj_tag(v___x_2138_) == 0)
{
lean_object* v_a_2139_; lean_object* v___y_2141_; lean_object* v___y_2144_; 
v_a_2139_ = lean_ctor_get(v___x_2138_, 0);
lean_inc(v_a_2139_);
lean_dec_ref_known(v___x_2138_, 1);
if (lean_obj_tag(v_a_2139_) == 0)
{
lean_inc_ref(v_h_2086_);
v___y_2144_ = v_h_2086_;
goto v___jp_2143_;
}
else
{
lean_object* v_val_2151_; 
v_val_2151_ = lean_ctor_get(v_a_2139_, 0);
lean_inc(v_val_2151_);
lean_dec_ref_known(v_a_2139_, 1);
v___y_2144_ = v_val_2151_;
goto v___jp_2143_;
}
v___jp_2140_:
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Lean_mkAppB(v_g_2084_, v_a_2137_, v___y_2141_);
v_a_2097_ = v___x_2142_;
goto v___jp_2096_;
}
v___jp_2143_:
{
size_t v___x_2145_; size_t v___x_2146_; uint8_t v___x_2147_; 
v___x_2145_ = lean_ptr_addr(v_prop_2085_);
lean_dec_ref(v_prop_2085_);
v___x_2146_ = lean_ptr_addr(v_a_2137_);
v___x_2147_ = lean_usize_dec_eq(v___x_2145_, v___x_2146_);
if (v___x_2147_ == 0)
{
lean_dec_ref(v_h_2086_);
v___y_2141_ = v___y_2144_;
goto v___jp_2140_;
}
else
{
size_t v___x_2148_; size_t v___x_2149_; uint8_t v___x_2150_; 
v___x_2148_ = lean_ptr_addr(v_h_2086_);
lean_dec_ref(v_h_2086_);
v___x_2149_ = lean_ptr_addr(v___y_2144_);
v___x_2150_ = lean_usize_dec_eq(v___x_2148_, v___x_2149_);
if (v___x_2150_ == 0)
{
v___y_2141_ = v___y_2144_;
goto v___jp_2140_;
}
else
{
lean_dec_ref(v___y_2144_);
lean_dec(v_a_2137_);
lean_dec_ref(v_g_2084_);
lean_inc_ref(v_e_2087_);
v_a_2097_ = v_e_2087_;
goto v___jp_2096_;
}
}
}
}
else
{
lean_object* v_a_2152_; lean_object* v___x_2154_; uint8_t v_isShared_2155_; uint8_t v_isSharedCheck_2159_; 
lean_dec(v_a_2137_);
lean_dec_ref(v_e_2087_);
lean_dec_ref(v_h_2086_);
lean_dec_ref(v_prop_2085_);
lean_dec_ref(v_g_2084_);
v_a_2152_ = lean_ctor_get(v___x_2138_, 0);
v_isSharedCheck_2159_ = !lean_is_exclusive(v___x_2138_);
if (v_isSharedCheck_2159_ == 0)
{
v___x_2154_ = v___x_2138_;
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
else
{
lean_inc(v_a_2152_);
lean_dec(v___x_2138_);
v___x_2154_ = lean_box(0);
v_isShared_2155_ = v_isSharedCheck_2159_;
goto v_resetjp_2153_;
}
v_resetjp_2153_:
{
lean_object* v___x_2157_; 
if (v_isShared_2155_ == 0)
{
v___x_2157_ = v___x_2154_;
goto v_reusejp_2156_;
}
else
{
lean_object* v_reuseFailAlloc_2158_; 
v_reuseFailAlloc_2158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2158_, 0, v_a_2152_);
v___x_2157_ = v_reuseFailAlloc_2158_;
goto v_reusejp_2156_;
}
v_reusejp_2156_:
{
return v___x_2157_;
}
}
}
}
else
{
lean_dec_ref(v_e_2087_);
lean_dec_ref(v_h_2086_);
lean_dec_ref(v_prop_2085_);
lean_dec_ref(v_g_2084_);
return v___x_2136_;
}
}
else
{
lean_object* v_val_2160_; lean_object* v___x_2162_; uint8_t v_isShared_2163_; uint8_t v_isSharedCheck_2167_; 
lean_dec_ref(v_e_2087_);
lean_dec_ref(v_h_2086_);
lean_dec_ref(v_prop_2085_);
lean_dec_ref(v_g_2084_);
v_val_2160_ = lean_ctor_get(v___x_2135_, 0);
v_isSharedCheck_2167_ = !lean_is_exclusive(v___x_2135_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2162_ = v___x_2135_;
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
else
{
lean_inc(v_val_2160_);
lean_dec(v___x_2135_);
v___x_2162_ = lean_box(0);
v_isShared_2163_ = v_isSharedCheck_2167_;
goto v_resetjp_2161_;
}
v_resetjp_2161_:
{
lean_object* v___x_2165_; 
if (v_isShared_2163_ == 0)
{
lean_ctor_set_tag(v___x_2162_, 0);
v___x_2165_ = v___x_2162_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_val_2160_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
return v___x_2165_;
}
}
}
}
else
{
lean_object* v___x_2168_; lean_object* v_canon_2169_; lean_object* v_cacheInType_2170_; lean_object* v___x_2171_; 
lean_dec_ref(v_g_2084_);
v___x_2168_ = lean_st_ref_get(v_a_2090_);
v_canon_2169_ = lean_ctor_get(v___x_2168_, 11);
lean_inc_ref(v_canon_2169_);
lean_dec(v___x_2168_);
v_cacheInType_2170_ = lean_ctor_get(v_canon_2169_, 1);
lean_inc_ref(v_cacheInType_2170_);
lean_dec_ref(v_canon_2169_);
v___x_2171_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_2170_, v_e_2087_);
lean_dec_ref(v_cacheInType_2170_);
if (lean_obj_tag(v___x_2171_) == 0)
{
lean_object* v___x_2172_; 
v___x_2172_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_2085_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
if (lean_obj_tag(v___x_2172_) == 0)
{
lean_object* v_a_2173_; uint8_t v___x_2174_; lean_object* v___x_2175_; 
v_a_2173_ = lean_ctor_get(v___x_2172_, 0);
lean_inc(v_a_2173_);
lean_dec_ref_known(v___x_2172_, 1);
v___x_2174_ = 0;
v___x_2175_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_h_2086_, v_a_2173_, v___x_2174_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_, v_a_2092_, v_a_2093_, v_a_2094_);
if (lean_obj_tag(v___x_2175_) == 0)
{
lean_object* v_a_2176_; lean_object* v___x_2178_; uint8_t v_isShared_2179_; uint8_t v_isSharedCheck_2216_; 
v_a_2176_ = lean_ctor_get(v___x_2175_, 0);
v_isSharedCheck_2216_ = !lean_is_exclusive(v___x_2175_);
if (v_isSharedCheck_2216_ == 0)
{
v___x_2178_ = v___x_2175_;
v_isShared_2179_ = v_isSharedCheck_2216_;
goto v_resetjp_2177_;
}
else
{
lean_inc(v_a_2176_);
lean_dec(v___x_2175_);
v___x_2178_ = lean_box(0);
v_isShared_2179_ = v_isSharedCheck_2216_;
goto v_resetjp_2177_;
}
v_resetjp_2177_:
{
lean_object* v___x_2180_; lean_object* v_canon_2181_; lean_object* v_share_2182_; lean_object* v_maxFVar_2183_; lean_object* v_proofInstInfo_2184_; lean_object* v_proofInstInfoFVar_2185_; lean_object* v_letValue_2186_; lean_object* v_inferType_2187_; lean_object* v_getLevel_2188_; lean_object* v_congrInfo_2189_; lean_object* v_defEqI_2190_; lean_object* v_extensions_2191_; lean_object* v_issues_2192_; lean_object* v_instanceOverrides_2193_; uint8_t v_debug_2194_; lean_object* v___x_2196_; uint8_t v_isShared_2197_; uint8_t v_isSharedCheck_2215_; 
v___x_2180_ = lean_st_ref_take(v_a_2090_);
v_canon_2181_ = lean_ctor_get(v___x_2180_, 11);
v_share_2182_ = lean_ctor_get(v___x_2180_, 0);
v_maxFVar_2183_ = lean_ctor_get(v___x_2180_, 1);
v_proofInstInfo_2184_ = lean_ctor_get(v___x_2180_, 2);
v_proofInstInfoFVar_2185_ = lean_ctor_get(v___x_2180_, 3);
v_letValue_2186_ = lean_ctor_get(v___x_2180_, 4);
v_inferType_2187_ = lean_ctor_get(v___x_2180_, 5);
v_getLevel_2188_ = lean_ctor_get(v___x_2180_, 6);
v_congrInfo_2189_ = lean_ctor_get(v___x_2180_, 7);
v_defEqI_2190_ = lean_ctor_get(v___x_2180_, 8);
v_extensions_2191_ = lean_ctor_get(v___x_2180_, 9);
v_issues_2192_ = lean_ctor_get(v___x_2180_, 10);
v_instanceOverrides_2193_ = lean_ctor_get(v___x_2180_, 12);
v_debug_2194_ = lean_ctor_get_uint8(v___x_2180_, sizeof(void*)*13);
v_isSharedCheck_2215_ = !lean_is_exclusive(v___x_2180_);
if (v_isSharedCheck_2215_ == 0)
{
v___x_2196_ = v___x_2180_;
v_isShared_2197_ = v_isSharedCheck_2215_;
goto v_resetjp_2195_;
}
else
{
lean_inc(v_instanceOverrides_2193_);
lean_inc(v_canon_2181_);
lean_inc(v_issues_2192_);
lean_inc(v_extensions_2191_);
lean_inc(v_defEqI_2190_);
lean_inc(v_congrInfo_2189_);
lean_inc(v_getLevel_2188_);
lean_inc(v_inferType_2187_);
lean_inc(v_letValue_2186_);
lean_inc(v_proofInstInfoFVar_2185_);
lean_inc(v_proofInstInfo_2184_);
lean_inc(v_maxFVar_2183_);
lean_inc(v_share_2182_);
lean_dec(v___x_2180_);
v___x_2196_ = lean_box(0);
v_isShared_2197_ = v_isSharedCheck_2215_;
goto v_resetjp_2195_;
}
v_resetjp_2195_:
{
lean_object* v_cache_2198_; lean_object* v_cacheInType_2199_; lean_object* v___x_2201_; uint8_t v_isShared_2202_; uint8_t v_isSharedCheck_2214_; 
v_cache_2198_ = lean_ctor_get(v_canon_2181_, 0);
v_cacheInType_2199_ = lean_ctor_get(v_canon_2181_, 1);
v_isSharedCheck_2214_ = !lean_is_exclusive(v_canon_2181_);
if (v_isSharedCheck_2214_ == 0)
{
v___x_2201_ = v_canon_2181_;
v_isShared_2202_ = v_isSharedCheck_2214_;
goto v_resetjp_2200_;
}
else
{
lean_inc(v_cacheInType_2199_);
lean_inc(v_cache_2198_);
lean_dec(v_canon_2181_);
v___x_2201_ = lean_box(0);
v_isShared_2202_ = v_isSharedCheck_2214_;
goto v_resetjp_2200_;
}
v_resetjp_2200_:
{
lean_object* v___x_2203_; lean_object* v___x_2205_; 
lean_inc(v_a_2176_);
v___x_2203_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_2199_, v_e_2087_, v_a_2176_);
if (v_isShared_2202_ == 0)
{
lean_ctor_set(v___x_2201_, 1, v___x_2203_);
v___x_2205_ = v___x_2201_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2213_; 
v_reuseFailAlloc_2213_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2213_, 0, v_cache_2198_);
lean_ctor_set(v_reuseFailAlloc_2213_, 1, v___x_2203_);
v___x_2205_ = v_reuseFailAlloc_2213_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
lean_object* v___x_2207_; 
if (v_isShared_2197_ == 0)
{
lean_ctor_set(v___x_2196_, 11, v___x_2205_);
v___x_2207_ = v___x_2196_;
goto v_reusejp_2206_;
}
else
{
lean_object* v_reuseFailAlloc_2212_; 
v_reuseFailAlloc_2212_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2212_, 0, v_share_2182_);
lean_ctor_set(v_reuseFailAlloc_2212_, 1, v_maxFVar_2183_);
lean_ctor_set(v_reuseFailAlloc_2212_, 2, v_proofInstInfo_2184_);
lean_ctor_set(v_reuseFailAlloc_2212_, 3, v_proofInstInfoFVar_2185_);
lean_ctor_set(v_reuseFailAlloc_2212_, 4, v_letValue_2186_);
lean_ctor_set(v_reuseFailAlloc_2212_, 5, v_inferType_2187_);
lean_ctor_set(v_reuseFailAlloc_2212_, 6, v_getLevel_2188_);
lean_ctor_set(v_reuseFailAlloc_2212_, 7, v_congrInfo_2189_);
lean_ctor_set(v_reuseFailAlloc_2212_, 8, v_defEqI_2190_);
lean_ctor_set(v_reuseFailAlloc_2212_, 9, v_extensions_2191_);
lean_ctor_set(v_reuseFailAlloc_2212_, 10, v_issues_2192_);
lean_ctor_set(v_reuseFailAlloc_2212_, 11, v___x_2205_);
lean_ctor_set(v_reuseFailAlloc_2212_, 12, v_instanceOverrides_2193_);
lean_ctor_set_uint8(v_reuseFailAlloc_2212_, sizeof(void*)*13, v_debug_2194_);
v___x_2207_ = v_reuseFailAlloc_2212_;
goto v_reusejp_2206_;
}
v_reusejp_2206_:
{
lean_object* v___x_2208_; lean_object* v___x_2210_; 
v___x_2208_ = lean_st_ref_put(v_a_2090_, v___x_2207_);
if (v_isShared_2179_ == 0)
{
v___x_2210_ = v___x_2178_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v_a_2176_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_2087_);
return v___x_2175_;
}
}
else
{
lean_dec_ref(v_e_2087_);
lean_dec_ref(v_h_2086_);
return v___x_2172_;
}
}
else
{
lean_object* v_val_2217_; lean_object* v___x_2219_; uint8_t v_isShared_2220_; uint8_t v_isSharedCheck_2224_; 
lean_dec_ref(v_e_2087_);
lean_dec_ref(v_h_2086_);
lean_dec_ref(v_prop_2085_);
v_val_2217_ = lean_ctor_get(v___x_2171_, 0);
v_isSharedCheck_2224_ = !lean_is_exclusive(v___x_2171_);
if (v_isSharedCheck_2224_ == 0)
{
v___x_2219_ = v___x_2171_;
v_isShared_2220_ = v_isSharedCheck_2224_;
goto v_resetjp_2218_;
}
else
{
lean_inc(v_val_2217_);
lean_dec(v___x_2171_);
v___x_2219_ = lean_box(0);
v_isShared_2220_ = v_isSharedCheck_2224_;
goto v_resetjp_2218_;
}
v_resetjp_2218_:
{
lean_object* v___x_2222_; 
if (v_isShared_2220_ == 0)
{
lean_ctor_set_tag(v___x_2219_, 0);
v___x_2222_ = v___x_2219_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v_val_2217_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
}
}
v___jp_2096_:
{
lean_object* v___x_2098_; lean_object* v_canon_2099_; lean_object* v_share_2100_; lean_object* v_maxFVar_2101_; lean_object* v_proofInstInfo_2102_; lean_object* v_proofInstInfoFVar_2103_; lean_object* v_letValue_2104_; lean_object* v_inferType_2105_; lean_object* v_getLevel_2106_; lean_object* v_congrInfo_2107_; lean_object* v_defEqI_2108_; lean_object* v_extensions_2109_; lean_object* v_issues_2110_; lean_object* v_instanceOverrides_2111_; uint8_t v_debug_2112_; lean_object* v___x_2114_; uint8_t v_isShared_2115_; uint8_t v_isSharedCheck_2131_; 
v___x_2098_ = lean_st_ref_take(v_a_2090_);
v_canon_2099_ = lean_ctor_get(v___x_2098_, 11);
v_share_2100_ = lean_ctor_get(v___x_2098_, 0);
v_maxFVar_2101_ = lean_ctor_get(v___x_2098_, 1);
v_proofInstInfo_2102_ = lean_ctor_get(v___x_2098_, 2);
v_proofInstInfoFVar_2103_ = lean_ctor_get(v___x_2098_, 3);
v_letValue_2104_ = lean_ctor_get(v___x_2098_, 4);
v_inferType_2105_ = lean_ctor_get(v___x_2098_, 5);
v_getLevel_2106_ = lean_ctor_get(v___x_2098_, 6);
v_congrInfo_2107_ = lean_ctor_get(v___x_2098_, 7);
v_defEqI_2108_ = lean_ctor_get(v___x_2098_, 8);
v_extensions_2109_ = lean_ctor_get(v___x_2098_, 9);
v_issues_2110_ = lean_ctor_get(v___x_2098_, 10);
v_instanceOverrides_2111_ = lean_ctor_get(v___x_2098_, 12);
v_debug_2112_ = lean_ctor_get_uint8(v___x_2098_, sizeof(void*)*13);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2098_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2114_ = v___x_2098_;
v_isShared_2115_ = v_isSharedCheck_2131_;
goto v_resetjp_2113_;
}
else
{
lean_inc(v_instanceOverrides_2111_);
lean_inc(v_canon_2099_);
lean_inc(v_issues_2110_);
lean_inc(v_extensions_2109_);
lean_inc(v_defEqI_2108_);
lean_inc(v_congrInfo_2107_);
lean_inc(v_getLevel_2106_);
lean_inc(v_inferType_2105_);
lean_inc(v_letValue_2104_);
lean_inc(v_proofInstInfoFVar_2103_);
lean_inc(v_proofInstInfo_2102_);
lean_inc(v_maxFVar_2101_);
lean_inc(v_share_2100_);
lean_dec(v___x_2098_);
v___x_2114_ = lean_box(0);
v_isShared_2115_ = v_isSharedCheck_2131_;
goto v_resetjp_2113_;
}
v_resetjp_2113_:
{
lean_object* v_cache_2116_; lean_object* v_cacheInType_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2130_; 
v_cache_2116_ = lean_ctor_get(v_canon_2099_, 0);
v_cacheInType_2117_ = lean_ctor_get(v_canon_2099_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_canon_2099_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2119_ = v_canon_2099_;
v_isShared_2120_ = v_isSharedCheck_2130_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_cacheInType_2117_);
lean_inc(v_cache_2116_);
lean_dec(v_canon_2099_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2130_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___x_2121_; lean_object* v___x_2123_; 
lean_inc_ref(v_a_2097_);
v___x_2121_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_2116_, v_e_2087_, v_a_2097_);
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 0, v___x_2121_);
v___x_2123_ = v___x_2119_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2129_, 1, v_cacheInType_2117_);
v___x_2123_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
lean_object* v___x_2125_; 
if (v_isShared_2115_ == 0)
{
lean_ctor_set(v___x_2114_, 11, v___x_2123_);
v___x_2125_ = v___x_2114_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2128_; 
v_reuseFailAlloc_2128_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_2128_, 0, v_share_2100_);
lean_ctor_set(v_reuseFailAlloc_2128_, 1, v_maxFVar_2101_);
lean_ctor_set(v_reuseFailAlloc_2128_, 2, v_proofInstInfo_2102_);
lean_ctor_set(v_reuseFailAlloc_2128_, 3, v_proofInstInfoFVar_2103_);
lean_ctor_set(v_reuseFailAlloc_2128_, 4, v_letValue_2104_);
lean_ctor_set(v_reuseFailAlloc_2128_, 5, v_inferType_2105_);
lean_ctor_set(v_reuseFailAlloc_2128_, 6, v_getLevel_2106_);
lean_ctor_set(v_reuseFailAlloc_2128_, 7, v_congrInfo_2107_);
lean_ctor_set(v_reuseFailAlloc_2128_, 8, v_defEqI_2108_);
lean_ctor_set(v_reuseFailAlloc_2128_, 9, v_extensions_2109_);
lean_ctor_set(v_reuseFailAlloc_2128_, 10, v_issues_2110_);
lean_ctor_set(v_reuseFailAlloc_2128_, 11, v___x_2123_);
lean_ctor_set(v_reuseFailAlloc_2128_, 12, v_instanceOverrides_2111_);
lean_ctor_set_uint8(v_reuseFailAlloc_2128_, sizeof(void*)*13, v_debug_2112_);
v___x_2125_ = v_reuseFailAlloc_2128_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
lean_object* v___x_2126_; lean_object* v___x_2127_; 
v___x_2126_ = lean_st_ref_put(v_a_2090_, v___x_2125_);
v___x_2127_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2127_, 0, v_a_2097_);
return v___x_2127_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(lean_object* v___x_2225_, lean_object* v_snd_2226_, lean_object* v_a_2227_, uint8_t v___x_2228_, lean_object* v_fst_2229_, lean_object* v_f_2230_, lean_object* v___x_2231_, lean_object* v___x_2232_, lean_object* v___x_2233_, lean_object* v_____r_2234_, uint8_t v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_arg_x27_2244_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; uint8_t v___y_2273_; lean_object* v___y_2274_; lean_object* v___y_2275_; lean_object* v___y_2276_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2290_; lean_object* v___y_2291_; lean_object* v___y_2292_; uint8_t v___y_2293_; lean_object* v___y_2294_; lean_object* v___y_2295_; lean_object* v___y_2301_; lean_object* v___y_2302_; lean_object* v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; uint8_t v___y_2306_; lean_object* v___y_2307_; lean_object* v___x_2327_; 
lean_inc_ref(v___x_2225_);
v___x_2327_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v___x_2233_, v_a_2227_, v___x_2225_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
if (lean_obj_tag(v___x_2327_) == 0)
{
lean_object* v_a_2328_; uint8_t v___x_2329_; 
v_a_2328_ = lean_ctor_get(v___x_2327_, 0);
lean_inc(v_a_2328_);
lean_dec_ref_known(v___x_2327_, 1);
v___x_2329_ = lean_unbox(v_a_2328_);
lean_dec(v_a_2328_);
switch(v___x_2329_)
{
case 0:
{
lean_object* v___x_2330_; 
lean_inc_ref(v___x_2225_);
v___x_2330_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v___x_2225_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
if (lean_obj_tag(v___x_2330_) == 0)
{
lean_object* v_a_2331_; 
v_a_2331_ = lean_ctor_get(v___x_2330_, 0);
lean_inc(v_a_2331_);
lean_dec_ref_known(v___x_2330_, 1);
v_arg_x27_2244_ = v_a_2331_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2339_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2332_ = lean_ctor_get(v___x_2330_, 0);
v_isSharedCheck_2339_ = !lean_is_exclusive(v___x_2330_);
if (v_isSharedCheck_2339_ == 0)
{
v___x_2334_ = v___x_2330_;
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_a_2332_);
lean_dec(v___x_2330_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2339_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v_a_2332_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
return v___x_2337_;
}
}
}
}
case 1:
{
lean_object* v___x_2340_; 
lean_inc_ref(v___x_2225_);
v___x_2340_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v___x_2225_, v___y_2239_);
if (lean_obj_tag(v___x_2340_) == 0)
{
lean_object* v_a_2341_; lean_object* v___x_2342_; uint8_t v___x_2343_; 
v_a_2341_ = lean_ctor_get(v___x_2340_, 0);
lean_inc(v_a_2341_);
lean_dec_ref_known(v___x_2340_, 1);
v___x_2342_ = l_Lean_Expr_cleanupAnnotations(v_a_2341_);
lean_dec(v_a_2341_);
v___x_2343_ = l_Lean_Expr_isApp(v___x_2342_);
if (v___x_2343_ == 0)
{
lean_dec_ref(v___x_2342_);
goto v___jp_2318_;
}
else
{
lean_object* v___x_2344_; uint8_t v___x_2345_; 
v___x_2344_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2342_);
v___x_2345_ = l_Lean_Expr_isApp(v___x_2344_);
if (v___x_2345_ == 0)
{
lean_dec_ref(v___x_2344_);
lean_dec_ref(v___x_2342_);
goto v___jp_2318_;
}
else
{
lean_object* v_arg_2346_; lean_object* v_arg_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; uint8_t v___x_2350_; 
v_arg_2346_ = lean_ctor_get(v___x_2342_, 1);
lean_inc_ref(v_arg_2346_);
lean_dec_ref(v___x_2342_);
v_arg_2347_ = lean_ctor_get(v___x_2344_, 1);
lean_inc_ref(v_arg_2347_);
v___x_2348_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2344_);
lean_dec_ref(v___x_2344_);
v___x_2349_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1));
v___x_2350_ = l_Lean_Expr_isConstOf(v___x_2348_, v___x_2349_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; uint8_t v___x_2352_; 
v___x_2351_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2352_ = l_Lean_Expr_isConstOf(v___x_2348_, v___x_2351_);
if (v___x_2352_ == 0)
{
lean_dec_ref(v___x_2348_);
lean_dec_ref(v_arg_2347_);
lean_dec_ref(v_arg_2346_);
goto v___jp_2318_;
}
else
{
lean_object* v___x_2353_; 
lean_inc_ref(v___x_2225_);
v___x_2353_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v___x_2348_, v_arg_2347_, v_arg_2346_, v___x_2225_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
if (lean_obj_tag(v___x_2353_) == 0)
{
lean_object* v_a_2354_; 
v_a_2354_ = lean_ctor_get(v___x_2353_, 0);
lean_inc(v_a_2354_);
lean_dec_ref_known(v___x_2353_, 1);
v_arg_x27_2244_ = v_a_2354_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2355_; lean_object* v___x_2357_; uint8_t v_isShared_2358_; uint8_t v_isSharedCheck_2362_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2355_ = lean_ctor_get(v___x_2353_, 0);
v_isSharedCheck_2362_ = !lean_is_exclusive(v___x_2353_);
if (v_isSharedCheck_2362_ == 0)
{
v___x_2357_ = v___x_2353_;
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
else
{
lean_inc(v_a_2355_);
lean_dec(v___x_2353_);
v___x_2357_ = lean_box(0);
v_isShared_2358_ = v_isSharedCheck_2362_;
goto v_resetjp_2356_;
}
v_resetjp_2356_:
{
lean_object* v___x_2360_; 
if (v_isShared_2358_ == 0)
{
v___x_2360_ = v___x_2357_;
goto v_reusejp_2359_;
}
else
{
lean_object* v_reuseFailAlloc_2361_; 
v_reuseFailAlloc_2361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2361_, 0, v_a_2355_);
v___x_2360_ = v_reuseFailAlloc_2361_;
goto v_reusejp_2359_;
}
v_reusejp_2359_:
{
return v___x_2360_;
}
}
}
}
}
else
{
lean_object* v___x_2363_; 
lean_inc_ref(v___x_2225_);
v___x_2363_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(v___x_2348_, v_arg_2347_, v_arg_2346_, v___x_2225_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
if (lean_obj_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v_arg_x27_2244_ = v_a_2364_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2365_; lean_object* v___x_2367_; uint8_t v_isShared_2368_; uint8_t v_isSharedCheck_2372_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2365_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2372_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2372_ == 0)
{
v___x_2367_ = v___x_2363_;
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
else
{
lean_inc(v_a_2365_);
lean_dec(v___x_2363_);
v___x_2367_ = lean_box(0);
v_isShared_2368_ = v_isSharedCheck_2372_;
goto v_resetjp_2366_;
}
v_resetjp_2366_:
{
lean_object* v___x_2370_; 
if (v_isShared_2368_ == 0)
{
v___x_2370_ = v___x_2367_;
goto v_reusejp_2369_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v_a_2365_);
v___x_2370_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2369_;
}
v_reusejp_2369_:
{
return v___x_2370_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2373_; lean_object* v___x_2375_; uint8_t v_isShared_2376_; uint8_t v_isSharedCheck_2380_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2373_ = lean_ctor_get(v___x_2340_, 0);
v_isSharedCheck_2380_ = !lean_is_exclusive(v___x_2340_);
if (v_isSharedCheck_2380_ == 0)
{
v___x_2375_ = v___x_2340_;
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
else
{
lean_inc(v_a_2373_);
lean_dec(v___x_2340_);
v___x_2375_ = lean_box(0);
v_isShared_2376_ = v_isSharedCheck_2380_;
goto v_resetjp_2374_;
}
v_resetjp_2374_:
{
lean_object* v___x_2378_; 
if (v_isShared_2376_ == 0)
{
v___x_2378_ = v___x_2375_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2379_; 
v_reuseFailAlloc_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2379_, 0, v_a_2373_);
v___x_2378_ = v_reuseFailAlloc_2379_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
return v___x_2378_;
}
}
}
}
default: 
{
goto v___jp_2256_;
}
}
}
else
{
lean_object* v_a_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2388_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2381_ = lean_ctor_get(v___x_2327_, 0);
v_isSharedCheck_2388_ = !lean_is_exclusive(v___x_2327_);
if (v_isSharedCheck_2388_ == 0)
{
v___x_2383_ = v___x_2327_;
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_a_2381_);
lean_dec(v___x_2327_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2388_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2386_; 
if (v_isShared_2384_ == 0)
{
v___x_2386_ = v___x_2383_;
goto v_reusejp_2385_;
}
else
{
lean_object* v_reuseFailAlloc_2387_; 
v_reuseFailAlloc_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2387_, 0, v_a_2381_);
v___x_2386_ = v_reuseFailAlloc_2387_;
goto v_reusejp_2385_;
}
v_reusejp_2385_:
{
return v___x_2386_;
}
}
}
v___jp_2243_:
{
size_t v___x_2245_; size_t v___x_2246_; uint8_t v___x_2247_; 
v___x_2245_ = lean_ptr_addr(v___x_2225_);
lean_dec_ref(v___x_2225_);
v___x_2246_ = lean_ptr_addr(v_arg_x27_2244_);
v___x_2247_ = lean_usize_dec_eq(v___x_2245_, v___x_2246_);
if (v___x_2247_ == 0)
{
lean_object* v___x_2248_; lean_object* v___x_2249_; lean_object* v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; 
lean_dec(v_fst_2229_);
v___x_2248_ = lean_array_fset(v_snd_2226_, v_a_2227_, v_arg_x27_2244_);
v___x_2249_ = lean_box(v___x_2228_);
v___x_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2249_);
lean_ctor_set(v___x_2250_, 1, v___x_2248_);
v___x_2251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2251_, 0, v___x_2250_);
v___x_2252_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2252_, 0, v___x_2251_);
return v___x_2252_;
}
else
{
lean_object* v___x_2253_; lean_object* v___x_2254_; lean_object* v___x_2255_; 
lean_dec_ref(v_arg_x27_2244_);
v___x_2253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2253_, 0, v_fst_2229_);
lean_ctor_set(v___x_2253_, 1, v_snd_2226_);
v___x_2254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2254_, 0, v___x_2253_);
v___x_2255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
return v___x_2255_;
}
}
v___jp_2256_:
{
lean_object* v___x_2257_; 
lean_inc_ref(v___x_2225_);
v___x_2257_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_2225_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
if (lean_obj_tag(v___x_2257_) == 0)
{
lean_object* v_a_2258_; 
v_a_2258_ = lean_ctor_get(v___x_2257_, 0);
lean_inc(v_a_2258_);
lean_dec_ref_known(v___x_2257_, 1);
v_arg_x27_2244_ = v_a_2258_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2259_; lean_object* v___x_2261_; uint8_t v_isShared_2262_; uint8_t v_isSharedCheck_2266_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2259_ = lean_ctor_get(v___x_2257_, 0);
v_isSharedCheck_2266_ = !lean_is_exclusive(v___x_2257_);
if (v_isSharedCheck_2266_ == 0)
{
v___x_2261_ = v___x_2257_;
v_isShared_2262_ = v_isSharedCheck_2266_;
goto v_resetjp_2260_;
}
else
{
lean_inc(v_a_2259_);
lean_dec(v___x_2257_);
v___x_2261_ = lean_box(0);
v_isShared_2262_ = v_isSharedCheck_2266_;
goto v_resetjp_2260_;
}
v_resetjp_2260_:
{
lean_object* v___x_2264_; 
if (v_isShared_2262_ == 0)
{
v___x_2264_ = v___x_2261_;
goto v_reusejp_2263_;
}
else
{
lean_object* v_reuseFailAlloc_2265_; 
v_reuseFailAlloc_2265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2265_, 0, v_a_2259_);
v___x_2264_ = v_reuseFailAlloc_2265_;
goto v_reusejp_2263_;
}
v_reusejp_2263_:
{
return v___x_2264_;
}
}
}
}
v___jp_2267_:
{
lean_object* v___x_2277_; 
lean_inc_ref(v___x_2225_);
v___x_2277_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(v_f_2230_, v___y_2274_, v___y_2276_, v___x_2225_, v___y_2273_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2268_, v___y_2275_);
if (lean_obj_tag(v___x_2277_) == 0)
{
lean_object* v_a_2278_; 
v_a_2278_ = lean_ctor_get(v___x_2277_, 0);
lean_inc(v_a_2278_);
lean_dec_ref_known(v___x_2277_, 1);
v_arg_x27_2244_ = v_a_2278_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2286_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2279_ = lean_ctor_get(v___x_2277_, 0);
v_isSharedCheck_2286_ = !lean_is_exclusive(v___x_2277_);
if (v_isSharedCheck_2286_ == 0)
{
v___x_2281_ = v___x_2277_;
v_isShared_2282_ = v_isSharedCheck_2286_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_a_2279_);
lean_dec(v___x_2277_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2286_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2284_; 
if (v_isShared_2282_ == 0)
{
v___x_2284_ = v___x_2281_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2285_; 
v_reuseFailAlloc_2285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2285_, 0, v_a_2279_);
v___x_2284_ = v_reuseFailAlloc_2285_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
return v___x_2284_;
}
}
}
}
v___jp_2287_:
{
lean_object* v___x_2296_; uint8_t v___x_2297_; 
v___x_2296_ = lean_unsigned_to_nat(1u);
v___x_2297_ = lean_nat_dec_lt(v___x_2296_, v___x_2231_);
if (v___x_2297_ == 0)
{
lean_object* v___x_2298_; 
v___x_2298_ = l_outOfBounds___redArg(v___x_2232_);
v___y_2268_ = v___y_2289_;
v___y_2269_ = v___y_2288_;
v___y_2270_ = v___y_2290_;
v___y_2271_ = v___y_2291_;
v___y_2272_ = v___y_2292_;
v___y_2273_ = v___y_2293_;
v___y_2274_ = v___y_2295_;
v___y_2275_ = v___y_2294_;
v___y_2276_ = v___x_2298_;
goto v___jp_2267_;
}
else
{
lean_object* v___x_2299_; 
v___x_2299_ = lean_array_fget_borrowed(v_snd_2226_, v___x_2296_);
lean_inc(v___x_2299_);
v___y_2268_ = v___y_2289_;
v___y_2269_ = v___y_2288_;
v___y_2270_ = v___y_2290_;
v___y_2271_ = v___y_2291_;
v___y_2272_ = v___y_2292_;
v___y_2273_ = v___y_2293_;
v___y_2274_ = v___y_2295_;
v___y_2275_ = v___y_2294_;
v___y_2276_ = v___x_2299_;
goto v___jp_2267_;
}
}
v___jp_2300_:
{
lean_object* v___x_2308_; 
lean_inc_ref(v___x_2225_);
v___x_2308_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v___x_2225_, v___x_2228_, v___y_2306_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_, v___y_2301_, v___y_2307_);
if (lean_obj_tag(v___x_2308_) == 0)
{
lean_object* v_a_2309_; 
v_a_2309_ = lean_ctor_get(v___x_2308_, 0);
lean_inc(v_a_2309_);
lean_dec_ref_known(v___x_2308_, 1);
v_arg_x27_2244_ = v_a_2309_;
goto v___jp_2243_;
}
else
{
lean_object* v_a_2310_; lean_object* v___x_2312_; uint8_t v_isShared_2313_; uint8_t v_isSharedCheck_2317_; 
lean_dec(v_fst_2229_);
lean_dec(v_snd_2226_);
lean_dec_ref(v___x_2225_);
v_a_2310_ = lean_ctor_get(v___x_2308_, 0);
v_isSharedCheck_2317_ = !lean_is_exclusive(v___x_2308_);
if (v_isSharedCheck_2317_ == 0)
{
v___x_2312_ = v___x_2308_;
v_isShared_2313_ = v_isSharedCheck_2317_;
goto v_resetjp_2311_;
}
else
{
lean_inc(v_a_2310_);
lean_dec(v___x_2308_);
v___x_2312_ = lean_box(0);
v_isShared_2313_ = v_isSharedCheck_2317_;
goto v_resetjp_2311_;
}
v_resetjp_2311_:
{
lean_object* v___x_2315_; 
if (v_isShared_2313_ == 0)
{
v___x_2315_ = v___x_2312_;
goto v_reusejp_2314_;
}
else
{
lean_object* v_reuseFailAlloc_2316_; 
v_reuseFailAlloc_2316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2316_, 0, v_a_2310_);
v___x_2315_ = v_reuseFailAlloc_2316_;
goto v_reusejp_2314_;
}
v_reusejp_2314_:
{
return v___x_2315_;
}
}
}
}
v___jp_2318_:
{
lean_object* v___x_2319_; uint8_t v___x_2320_; 
v___x_2319_ = lean_unsigned_to_nat(2u);
v___x_2320_ = lean_nat_dec_eq(v_a_2227_, v___x_2319_);
if (v___x_2320_ == 0)
{
v___y_2301_ = v___y_2240_;
v___y_2302_ = v___y_2236_;
v___y_2303_ = v___y_2237_;
v___y_2304_ = v___y_2238_;
v___y_2305_ = v___y_2239_;
v___y_2306_ = v___y_2235_;
v___y_2307_ = v___y_2241_;
goto v___jp_2300_;
}
else
{
lean_object* v___x_2321_; uint8_t v___x_2322_; 
v___x_2321_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_2322_ = l_Lean_Expr_isConstOf(v_f_2230_, v___x_2321_);
if (v___x_2322_ == 0)
{
v___y_2301_ = v___y_2240_;
v___y_2302_ = v___y_2236_;
v___y_2303_ = v___y_2237_;
v___y_2304_ = v___y_2238_;
v___y_2305_ = v___y_2239_;
v___y_2306_ = v___y_2235_;
v___y_2307_ = v___y_2241_;
goto v___jp_2300_;
}
else
{
lean_object* v___x_2323_; uint8_t v___x_2324_; 
v___x_2323_ = lean_unsigned_to_nat(0u);
v___x_2324_ = lean_nat_dec_lt(v___x_2323_, v___x_2231_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; 
v___x_2325_ = l_outOfBounds___redArg(v___x_2232_);
v___y_2288_ = v___y_2236_;
v___y_2289_ = v___y_2240_;
v___y_2290_ = v___y_2237_;
v___y_2291_ = v___y_2238_;
v___y_2292_ = v___y_2239_;
v___y_2293_ = v___y_2235_;
v___y_2294_ = v___y_2241_;
v___y_2295_ = v___x_2325_;
goto v___jp_2287_;
}
else
{
lean_object* v___x_2326_; 
v___x_2326_ = lean_array_fget_borrowed(v_snd_2226_, v___x_2323_);
lean_inc(v___x_2326_);
v___y_2288_ = v___y_2236_;
v___y_2289_ = v___y_2240_;
v___y_2290_ = v___y_2237_;
v___y_2291_ = v___y_2238_;
v___y_2292_ = v___y_2239_;
v___y_2293_ = v___y_2235_;
v___y_2294_ = v___y_2241_;
v___y_2295_ = v___x_2326_;
goto v___jp_2287_;
}
}
}
}
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; 
v___x_2392_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_2393_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__1));
v___x_2394_ = l_Lean_Name_append(v___x_2393_, v___x_2392_);
return v___x_2394_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_2396_; lean_object* v___x_2397_; 
v___x_2396_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__3));
v___x_2397_ = l_Lean_stringToMessageData(v___x_2396_);
return v___x_2397_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6(void){
_start:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; 
v___x_2399_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__5));
v___x_2400_ = l_Lean_stringToMessageData(v___x_2399_);
return v___x_2400_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8(void){
_start:
{
lean_object* v___x_2402_; lean_object* v___x_2403_; 
v___x_2402_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__7));
v___x_2403_ = l_Lean_stringToMessageData(v___x_2402_);
return v___x_2403_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(lean_object* v_upperBound_2404_, lean_object* v___x_2405_, lean_object* v_f_2406_, lean_object* v___x_2407_, lean_object* v_a_2408_, lean_object* v_b_2409_, uint8_t v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_){
_start:
{
lean_object* v___y_2419_; uint8_t v___x_2441_; 
v___x_2441_ = lean_nat_dec_lt(v_a_2408_, v_upperBound_2404_);
if (v___x_2441_ == 0)
{
lean_object* v___x_2442_; 
lean_dec(v_a_2408_);
v___x_2442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2442_, 0, v_b_2409_);
return v___x_2442_;
}
else
{
lean_object* v_toCold_2443_; lean_object* v_options_2444_; lean_object* v_fst_2445_; lean_object* v_snd_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2511_; 
v_toCold_2443_ = lean_ctor_get(v___y_2415_, 0);
v_options_2444_ = lean_ctor_get(v_toCold_2443_, 2);
v_fst_2445_ = lean_ctor_get(v_b_2409_, 0);
v_snd_2446_ = lean_ctor_get(v_b_2409_, 1);
v_isSharedCheck_2511_ = !lean_is_exclusive(v_b_2409_);
if (v_isSharedCheck_2511_ == 0)
{
v___x_2448_ = v_b_2409_;
v_isShared_2449_ = v_isSharedCheck_2511_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_snd_2446_);
lean_inc(v_fst_2445_);
lean_dec(v_b_2409_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2511_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v_inheritedTraceOptions_2450_; uint8_t v_hasTrace_2451_; lean_object* v___x_2452_; lean_object* v___x_2453_; 
v_inheritedTraceOptions_2450_ = lean_ctor_get(v_toCold_2443_, 11);
v_hasTrace_2451_ = lean_ctor_get_uint8(v_options_2444_, sizeof(void*)*1);
v___x_2452_ = l_Lean_instInhabitedExpr;
v___x_2453_ = lean_array_fget(v_snd_2446_, v_a_2408_);
if (v_hasTrace_2451_ == 0)
{
lean_del_object(v___x_2448_);
goto v___jp_2454_;
}
else
{
lean_object* v___x_2457_; lean_object* v___x_2458_; uint8_t v___x_2459_; 
v___x_2457_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn___closed__3_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_));
v___x_2458_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__2);
v___x_2459_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2450_, v_options_2444_, v___x_2458_);
if (v___x_2459_ == 0)
{
lean_del_object(v___x_2448_);
goto v___jp_2454_;
}
else
{
lean_object* v___x_2460_; 
lean_inc(v___x_2453_);
v___x_2460_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v___x_2407_, v_a_2408_, v___x_2453_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
if (lean_obj_tag(v___x_2460_) == 0)
{
lean_object* v_a_2461_; lean_object* v___x_2462_; 
v_a_2461_ = lean_ctor_get(v___x_2460_, 0);
lean_inc(v_a_2461_);
lean_dec_ref_known(v___x_2460_, 1);
lean_inc(v___y_2416_);
lean_inc_ref(v___y_2415_);
lean_inc(v___y_2414_);
lean_inc_ref(v___y_2413_);
lean_inc(v___x_2453_);
v___x_2462_ = lean_infer_type(v___x_2453_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
if (lean_obj_tag(v___x_2462_) == 0)
{
lean_object* v_a_2463_; lean_object* v___x_2464_; lean_object* v___y_2466_; uint8_t v___x_2490_; 
v_a_2463_ = lean_ctor_get(v___x_2462_, 0);
lean_inc(v_a_2463_);
lean_dec_ref_known(v___x_2462_, 1);
v___x_2464_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__4);
v___x_2490_ = lean_unbox(v_a_2461_);
lean_dec(v_a_2461_);
switch(v___x_2490_)
{
case 0:
{
lean_object* v___x_2491_; 
v___x_2491_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__1));
v___y_2466_ = v___x_2491_;
goto v___jp_2465_;
}
case 1:
{
lean_object* v___x_2492_; 
v___x_2492_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__3));
v___y_2466_ = v___x_2492_;
goto v___jp_2465_;
}
case 2:
{
lean_object* v___x_2493_; 
v___x_2493_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__5));
v___y_2466_ = v___x_2493_;
goto v___jp_2465_;
}
default: 
{
lean_object* v___x_2494_; 
v___x_2494_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_instReprShouldCanonResult___lam__0___closed__7));
v___y_2466_ = v___x_2494_;
goto v___jp_2465_;
}
}
v___jp_2465_:
{
lean_object* v___x_2467_; lean_object* v___x_2469_; 
lean_inc(v___y_2466_);
v___x_2467_ = l_Lean_MessageData_ofFormat(v___y_2466_);
if (v_isShared_2449_ == 0)
{
lean_ctor_set_tag(v___x_2448_, 7);
lean_ctor_set(v___x_2448_, 1, v___x_2467_);
lean_ctor_set(v___x_2448_, 0, v___x_2464_);
v___x_2469_ = v___x_2448_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2489_; 
v_reuseFailAlloc_2489_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2489_, 0, v___x_2464_);
lean_ctor_set(v_reuseFailAlloc_2489_, 1, v___x_2467_);
v___x_2469_ = v_reuseFailAlloc_2489_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
lean_object* v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; 
v___x_2470_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__6);
v___x_2471_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2471_, 0, v___x_2469_);
lean_ctor_set(v___x_2471_, 1, v___x_2470_);
lean_inc(v___x_2453_);
v___x_2472_ = l_Lean_MessageData_ofExpr(v___x_2453_);
v___x_2473_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2473_, 0, v___x_2471_);
lean_ctor_set(v___x_2473_, 1, v___x_2472_);
v___x_2474_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___closed__8);
v___x_2475_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2473_);
lean_ctor_set(v___x_2475_, 1, v___x_2474_);
v___x_2476_ = l_Lean_MessageData_ofExpr(v_a_2463_);
v___x_2477_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2477_, 0, v___x_2475_);
lean_ctor_set(v___x_2477_, 1, v___x_2476_);
v___x_2478_ = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v___x_2457_, v___x_2477_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
if (lean_obj_tag(v___x_2478_) == 0)
{
lean_object* v_a_2479_; lean_object* v___x_2480_; 
v_a_2479_ = lean_ctor_get(v___x_2478_, 0);
lean_inc(v_a_2479_);
lean_dec_ref_known(v___x_2478_, 1);
v___x_2480_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_2453_, v_snd_2446_, v_a_2408_, v___x_2441_, v_fst_2445_, v_f_2406_, v___x_2405_, v___x_2452_, v___x_2407_, v_a_2479_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
v___y_2419_ = v___x_2480_;
goto v___jp_2418_;
}
else
{
lean_object* v_a_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2488_; 
lean_dec(v___x_2453_);
lean_dec(v_snd_2446_);
lean_dec(v_fst_2445_);
lean_dec(v_a_2408_);
v_a_2481_ = lean_ctor_get(v___x_2478_, 0);
v_isSharedCheck_2488_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2488_ == 0)
{
v___x_2483_ = v___x_2478_;
v_isShared_2484_ = v_isSharedCheck_2488_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_a_2481_);
lean_dec(v___x_2478_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2488_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v___x_2486_; 
if (v_isShared_2484_ == 0)
{
v___x_2486_ = v___x_2483_;
goto v_reusejp_2485_;
}
else
{
lean_object* v_reuseFailAlloc_2487_; 
v_reuseFailAlloc_2487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2487_, 0, v_a_2481_);
v___x_2486_ = v_reuseFailAlloc_2487_;
goto v_reusejp_2485_;
}
v_reusejp_2485_:
{
return v___x_2486_;
}
}
}
}
}
}
else
{
lean_object* v_a_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2502_; 
lean_dec(v_a_2461_);
lean_dec(v___x_2453_);
lean_del_object(v___x_2448_);
lean_dec(v_snd_2446_);
lean_dec(v_fst_2445_);
lean_dec(v_a_2408_);
v_a_2495_ = lean_ctor_get(v___x_2462_, 0);
v_isSharedCheck_2502_ = !lean_is_exclusive(v___x_2462_);
if (v_isSharedCheck_2502_ == 0)
{
v___x_2497_ = v___x_2462_;
v_isShared_2498_ = v_isSharedCheck_2502_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_a_2495_);
lean_dec(v___x_2462_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2502_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2500_; 
if (v_isShared_2498_ == 0)
{
v___x_2500_ = v___x_2497_;
goto v_reusejp_2499_;
}
else
{
lean_object* v_reuseFailAlloc_2501_; 
v_reuseFailAlloc_2501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2501_, 0, v_a_2495_);
v___x_2500_ = v_reuseFailAlloc_2501_;
goto v_reusejp_2499_;
}
v_reusejp_2499_:
{
return v___x_2500_;
}
}
}
}
else
{
lean_object* v_a_2503_; lean_object* v___x_2505_; uint8_t v_isShared_2506_; uint8_t v_isSharedCheck_2510_; 
lean_dec(v___x_2453_);
lean_del_object(v___x_2448_);
lean_dec(v_snd_2446_);
lean_dec(v_fst_2445_);
lean_dec(v_a_2408_);
v_a_2503_ = lean_ctor_get(v___x_2460_, 0);
v_isSharedCheck_2510_ = !lean_is_exclusive(v___x_2460_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2505_ = v___x_2460_;
v_isShared_2506_ = v_isSharedCheck_2510_;
goto v_resetjp_2504_;
}
else
{
lean_inc(v_a_2503_);
lean_dec(v___x_2460_);
v___x_2505_ = lean_box(0);
v_isShared_2506_ = v_isSharedCheck_2510_;
goto v_resetjp_2504_;
}
v_resetjp_2504_:
{
lean_object* v___x_2508_; 
if (v_isShared_2506_ == 0)
{
v___x_2508_ = v___x_2505_;
goto v_reusejp_2507_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v_a_2503_);
v___x_2508_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2507_;
}
v_reusejp_2507_:
{
return v___x_2508_;
}
}
}
}
}
v___jp_2454_:
{
lean_object* v___x_2455_; lean_object* v___x_2456_; 
v___x_2455_ = lean_box(0);
v___x_2456_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_2453_, v_snd_2446_, v_a_2408_, v___x_2441_, v_fst_2445_, v_f_2406_, v___x_2405_, v___x_2452_, v___x_2407_, v___x_2455_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
v___y_2419_ = v___x_2456_;
goto v___jp_2418_;
}
}
}
v___jp_2418_:
{
if (lean_obj_tag(v___y_2419_) == 0)
{
lean_object* v_a_2420_; lean_object* v___x_2422_; uint8_t v_isShared_2423_; uint8_t v_isSharedCheck_2432_; 
v_a_2420_ = lean_ctor_get(v___y_2419_, 0);
v_isSharedCheck_2432_ = !lean_is_exclusive(v___y_2419_);
if (v_isSharedCheck_2432_ == 0)
{
v___x_2422_ = v___y_2419_;
v_isShared_2423_ = v_isSharedCheck_2432_;
goto v_resetjp_2421_;
}
else
{
lean_inc(v_a_2420_);
lean_dec(v___y_2419_);
v___x_2422_ = lean_box(0);
v_isShared_2423_ = v_isSharedCheck_2432_;
goto v_resetjp_2421_;
}
v_resetjp_2421_:
{
if (lean_obj_tag(v_a_2420_) == 0)
{
lean_object* v_a_2424_; lean_object* v___x_2426_; 
lean_dec(v_a_2408_);
v_a_2424_ = lean_ctor_get(v_a_2420_, 0);
lean_inc(v_a_2424_);
lean_dec_ref_known(v_a_2420_, 1);
if (v_isShared_2423_ == 0)
{
lean_ctor_set(v___x_2422_, 0, v_a_2424_);
v___x_2426_ = v___x_2422_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2427_; 
v_reuseFailAlloc_2427_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2427_, 0, v_a_2424_);
v___x_2426_ = v_reuseFailAlloc_2427_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
return v___x_2426_;
}
}
else
{
lean_object* v_a_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; 
lean_del_object(v___x_2422_);
v_a_2428_ = lean_ctor_get(v_a_2420_, 0);
lean_inc(v_a_2428_);
lean_dec_ref_known(v_a_2420_, 1);
v___x_2429_ = lean_unsigned_to_nat(1u);
v___x_2430_ = lean_nat_add(v_a_2408_, v___x_2429_);
lean_dec(v_a_2408_);
v_a_2408_ = v___x_2430_;
v_b_2409_ = v_a_2428_;
goto _start;
}
}
}
else
{
lean_object* v_a_2433_; lean_object* v___x_2435_; uint8_t v_isShared_2436_; uint8_t v_isSharedCheck_2440_; 
lean_dec(v_a_2408_);
v_a_2433_ = lean_ctor_get(v___y_2419_, 0);
v_isSharedCheck_2440_ = !lean_is_exclusive(v___y_2419_);
if (v_isSharedCheck_2440_ == 0)
{
v___x_2435_ = v___y_2419_;
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
else
{
lean_inc(v_a_2433_);
lean_dec(v___y_2419_);
v___x_2435_ = lean_box(0);
v_isShared_2436_ = v_isSharedCheck_2440_;
goto v_resetjp_2434_;
}
v_resetjp_2434_:
{
lean_object* v___x_2438_; 
if (v_isShared_2436_ == 0)
{
v___x_2438_ = v___x_2435_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2439_; 
v_reuseFailAlloc_2439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2439_, 0, v_a_2433_);
v___x_2438_ = v_reuseFailAlloc_2439_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
return v___x_2438_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13(lean_object* v_e_2512_, lean_object* v_x_2513_, lean_object* v_x_2514_, lean_object* v_x_2515_, uint8_t v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_){
_start:
{
lean_object* v___y_2525_; uint8_t v_modified_2526_; lean_object* v_f_2527_; uint8_t v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2530_; lean_object* v___y_2531_; lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v_args_2583_; uint8_t v_modified_2584_; uint8_t v___y_2585_; lean_object* v___y_2586_; lean_object* v___y_2587_; lean_object* v___y_2588_; lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; uint8_t v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; 
if (lean_obj_tag(v_x_2513_) == 5)
{
lean_object* v_fn_2620_; lean_object* v_arg_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; 
v_fn_2620_ = lean_ctor_get(v_x_2513_, 0);
lean_inc_ref(v_fn_2620_);
v_arg_2621_ = lean_ctor_get(v_x_2513_, 1);
lean_inc_ref(v_arg_2621_);
lean_dec_ref_known(v_x_2513_, 2);
v___x_2622_ = lean_array_set(v_x_2514_, v_x_2515_, v_arg_2621_);
v___x_2623_ = lean_unsigned_to_nat(1u);
v___x_2624_ = lean_nat_sub(v_x_2515_, v___x_2623_);
lean_dec(v_x_2515_);
v_x_2513_ = v_fn_2620_;
v_x_2514_ = v___x_2622_;
v_x_2515_ = v___x_2624_;
goto _start;
}
else
{
lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
lean_dec(v_x_2515_);
v___x_2626_ = lean_array_get_size(v_x_2514_);
v___x_2627_ = lean_unsigned_to_nat(2u);
v___x_2628_ = lean_nat_dec_eq(v___x_2626_, v___x_2627_);
if (v___x_2628_ == 0)
{
v___y_2599_ = v___y_2516_;
v___y_2600_ = v___y_2517_;
v___y_2601_ = v___y_2518_;
v___y_2602_ = v___y_2519_;
v___y_2603_ = v___y_2520_;
v___y_2604_ = v___y_2521_;
v___y_2605_ = v___y_2522_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2629_; lean_object* v___x_2630_; uint8_t v___x_2631_; 
v___x_2629_ = l_Lean_instInhabitedExpr;
v___x_2630_ = ((lean_object*)(l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___closed__1));
v___x_2631_ = l_Lean_Expr_isConstOf(v_x_2513_, v___x_2630_);
if (v___x_2631_ == 0)
{
lean_object* v___x_2632_; uint8_t v___x_2633_; 
v___x_2632_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2633_ = l_Lean_Expr_isConstOf(v_x_2513_, v___x_2632_);
if (v___x_2633_ == 0)
{
v___y_2599_ = v___y_2516_;
v___y_2600_ = v___y_2517_;
v___y_2601_ = v___y_2518_;
v___y_2602_ = v___y_2519_;
v___y_2603_ = v___y_2520_;
v___y_2604_ = v___y_2521_;
v___y_2605_ = v___y_2522_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2634_ = lean_unsigned_to_nat(0u);
v___x_2635_ = lean_array_get(v___x_2629_, v_x_2514_, v___x_2634_);
v___x_2636_ = lean_unsigned_to_nat(1u);
v___x_2637_ = lean_array_get(v___x_2629_, v_x_2514_, v___x_2636_);
lean_dec_ref(v_x_2514_);
v___x_2638_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_x_2513_, v___x_2635_, v___x_2637_, v_e_2512_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_);
return v___x_2638_;
}
}
else
{
lean_object* v___x_2639_; lean_object* v_prop_2640_; lean_object* v___x_2641_; 
v___x_2639_ = lean_unsigned_to_nat(0u);
v_prop_2640_ = lean_array_get_borrowed(v___x_2629_, v_x_2514_, v___x_2639_);
lean_inc(v_prop_2640_);
v___x_2641_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_prop_2640_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_);
if (lean_obj_tag(v___x_2641_) == 0)
{
lean_object* v_a_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2658_; 
v_a_2642_ = lean_ctor_get(v___x_2641_, 0);
v_isSharedCheck_2658_ = !lean_is_exclusive(v___x_2641_);
if (v_isSharedCheck_2658_ == 0)
{
v___x_2644_ = v___x_2641_;
v_isShared_2645_ = v_isSharedCheck_2658_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_a_2642_);
lean_dec(v___x_2641_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2658_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
size_t v___x_2646_; size_t v___x_2647_; uint8_t v___x_2648_; 
v___x_2646_ = lean_ptr_addr(v_prop_2640_);
v___x_2647_ = lean_ptr_addr(v_a_2642_);
v___x_2648_ = lean_usize_dec_eq(v___x_2646_, v___x_2647_);
if (v___x_2648_ == 0)
{
lean_object* v___x_2649_; lean_object* v___x_2650_; lean_object* v___x_2651_; lean_object* v___x_2653_; 
lean_dec_ref(v_e_2512_);
v___x_2649_ = lean_unsigned_to_nat(1u);
v___x_2650_ = lean_array_get(v___x_2629_, v_x_2514_, v___x_2649_);
lean_dec_ref(v_x_2514_);
v___x_2651_ = l_Lean_mkAppB(v_x_2513_, v_a_2642_, v___x_2650_);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 0, v___x_2651_);
v___x_2653_ = v___x_2644_;
goto v_reusejp_2652_;
}
else
{
lean_object* v_reuseFailAlloc_2654_; 
v_reuseFailAlloc_2654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2654_, 0, v___x_2651_);
v___x_2653_ = v_reuseFailAlloc_2654_;
goto v_reusejp_2652_;
}
v_reusejp_2652_:
{
return v___x_2653_;
}
}
else
{
lean_object* v___x_2656_; 
lean_dec(v_a_2642_);
lean_dec_ref(v_x_2514_);
lean_dec_ref(v_x_2513_);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 0, v_e_2512_);
v___x_2656_ = v___x_2644_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v_e_2512_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
}
else
{
lean_dec_ref(v_x_2514_);
lean_dec_ref(v_x_2513_);
lean_dec_ref(v_e_2512_);
return v___x_2641_;
}
}
}
}
v___jp_2524_:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = lean_box(0);
lean_inc_ref(v_f_2527_);
v___x_2536_ = l_Lean_Meta_getFunInfo(v_f_2527_, v___x_2535_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_);
if (lean_obj_tag(v___x_2536_) == 0)
{
lean_object* v_a_2537_; lean_object* v_paramInfo_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2572_; 
v_a_2537_ = lean_ctor_get(v___x_2536_, 0);
lean_inc(v_a_2537_);
lean_dec_ref_known(v___x_2536_, 1);
v_paramInfo_2538_ = lean_ctor_get(v_a_2537_, 0);
v_isSharedCheck_2572_ = !lean_is_exclusive(v_a_2537_);
if (v_isSharedCheck_2572_ == 0)
{
lean_object* v_unused_2573_; 
v_unused_2573_ = lean_ctor_get(v_a_2537_, 1);
lean_dec(v_unused_2573_);
v___x_2540_ = v_a_2537_;
v_isShared_2541_ = v_isSharedCheck_2572_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_paramInfo_2538_);
lean_dec(v_a_2537_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2572_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2546_; 
v___x_2542_ = lean_array_get_size(v___y_2525_);
v___x_2543_ = lean_unsigned_to_nat(0u);
v___x_2544_ = lean_box(v_modified_2526_);
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 1, v___y_2525_);
lean_ctor_set(v___x_2540_, 0, v___x_2544_);
v___x_2546_ = v___x_2540_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2571_; 
v_reuseFailAlloc_2571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2571_, 0, v___x_2544_);
lean_ctor_set(v_reuseFailAlloc_2571_, 1, v___y_2525_);
v___x_2546_ = v_reuseFailAlloc_2571_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
lean_object* v___x_2547_; 
v___x_2547_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v___x_2542_, v___x_2542_, v_f_2527_, v_paramInfo_2538_, v___x_2543_, v___x_2546_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_, v___y_2532_, v___y_2533_, v___y_2534_);
lean_dec_ref(v_paramInfo_2538_);
if (lean_obj_tag(v___x_2547_) == 0)
{
lean_object* v_a_2548_; lean_object* v___x_2550_; uint8_t v_isShared_2551_; uint8_t v_isSharedCheck_2562_; 
v_a_2548_ = lean_ctor_get(v___x_2547_, 0);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2562_ == 0)
{
v___x_2550_ = v___x_2547_;
v_isShared_2551_ = v_isSharedCheck_2562_;
goto v_resetjp_2549_;
}
else
{
lean_inc(v_a_2548_);
lean_dec(v___x_2547_);
v___x_2550_ = lean_box(0);
v_isShared_2551_ = v_isSharedCheck_2562_;
goto v_resetjp_2549_;
}
v_resetjp_2549_:
{
lean_object* v_fst_2552_; uint8_t v___x_2553_; 
v_fst_2552_ = lean_ctor_get(v_a_2548_, 0);
v___x_2553_ = lean_unbox(v_fst_2552_);
if (v___x_2553_ == 0)
{
lean_object* v___x_2555_; 
lean_dec(v_a_2548_);
lean_dec_ref(v_f_2527_);
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 0, v_e_2512_);
v___x_2555_ = v___x_2550_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_e_2512_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
else
{
lean_object* v_snd_2557_; lean_object* v___x_2558_; lean_object* v___x_2560_; 
lean_dec_ref(v_e_2512_);
v_snd_2557_ = lean_ctor_get(v_a_2548_, 1);
lean_inc(v_snd_2557_);
lean_dec(v_a_2548_);
v___x_2558_ = l_Lean_mkAppN(v_f_2527_, v_snd_2557_);
lean_dec(v_snd_2557_);
if (v_isShared_2551_ == 0)
{
lean_ctor_set(v___x_2550_, 0, v___x_2558_);
v___x_2560_ = v___x_2550_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
else
{
lean_object* v_a_2563_; lean_object* v___x_2565_; uint8_t v_isShared_2566_; uint8_t v_isSharedCheck_2570_; 
lean_dec_ref(v_f_2527_);
lean_dec_ref(v_e_2512_);
v_a_2563_ = lean_ctor_get(v___x_2547_, 0);
v_isSharedCheck_2570_ = !lean_is_exclusive(v___x_2547_);
if (v_isSharedCheck_2570_ == 0)
{
v___x_2565_ = v___x_2547_;
v_isShared_2566_ = v_isSharedCheck_2570_;
goto v_resetjp_2564_;
}
else
{
lean_inc(v_a_2563_);
lean_dec(v___x_2547_);
v___x_2565_ = lean_box(0);
v_isShared_2566_ = v_isSharedCheck_2570_;
goto v_resetjp_2564_;
}
v_resetjp_2564_:
{
lean_object* v___x_2568_; 
if (v_isShared_2566_ == 0)
{
v___x_2568_ = v___x_2565_;
goto v_reusejp_2567_;
}
else
{
lean_object* v_reuseFailAlloc_2569_; 
v_reuseFailAlloc_2569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2569_, 0, v_a_2563_);
v___x_2568_ = v_reuseFailAlloc_2569_;
goto v_reusejp_2567_;
}
v_reusejp_2567_:
{
return v___x_2568_;
}
}
}
}
}
}
else
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2581_; 
lean_dec_ref(v_f_2527_);
lean_dec_ref(v___y_2525_);
lean_dec_ref(v_e_2512_);
v_a_2574_ = lean_ctor_get(v___x_2536_, 0);
v_isSharedCheck_2581_ = !lean_is_exclusive(v___x_2536_);
if (v_isSharedCheck_2581_ == 0)
{
v___x_2576_ = v___x_2536_;
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v___x_2536_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2581_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
lean_object* v___x_2579_; 
if (v_isShared_2577_ == 0)
{
v___x_2579_ = v___x_2576_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v_a_2574_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
return v___x_2579_;
}
}
}
}
v___jp_2582_:
{
lean_object* v___x_2592_; 
lean_inc_ref(v_x_2513_);
v___x_2592_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_x_2513_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_, v___y_2589_, v___y_2590_, v___y_2591_);
if (lean_obj_tag(v___x_2592_) == 0)
{
lean_object* v_a_2593_; size_t v___x_2594_; size_t v___x_2595_; uint8_t v___x_2596_; 
v_a_2593_ = lean_ctor_get(v___x_2592_, 0);
lean_inc(v_a_2593_);
lean_dec_ref_known(v___x_2592_, 1);
v___x_2594_ = lean_ptr_addr(v_x_2513_);
v___x_2595_ = lean_ptr_addr(v_a_2593_);
v___x_2596_ = lean_usize_dec_eq(v___x_2594_, v___x_2595_);
if (v___x_2596_ == 0)
{
uint8_t v___x_2597_; 
lean_dec_ref(v_x_2513_);
v___x_2597_ = 1;
v___y_2525_ = v_args_2583_;
v_modified_2526_ = v___x_2597_;
v_f_2527_ = v_a_2593_;
v___y_2528_ = v___y_2585_;
v___y_2529_ = v___y_2586_;
v___y_2530_ = v___y_2587_;
v___y_2531_ = v___y_2588_;
v___y_2532_ = v___y_2589_;
v___y_2533_ = v___y_2590_;
v___y_2534_ = v___y_2591_;
goto v___jp_2524_;
}
else
{
lean_dec(v_a_2593_);
v___y_2525_ = v_args_2583_;
v_modified_2526_ = v_modified_2584_;
v_f_2527_ = v_x_2513_;
v___y_2528_ = v___y_2585_;
v___y_2529_ = v___y_2586_;
v___y_2530_ = v___y_2587_;
v___y_2531_ = v___y_2588_;
v___y_2532_ = v___y_2589_;
v___y_2533_ = v___y_2590_;
v___y_2534_ = v___y_2591_;
goto v___jp_2524_;
}
}
else
{
lean_dec_ref(v_args_2583_);
lean_dec_ref(v_x_2513_);
lean_dec_ref(v_e_2512_);
return v___x_2592_;
}
}
v___jp_2598_:
{
uint8_t v_modified_2606_; lean_object* v___x_2607_; uint8_t v_modified_2608_; 
v_modified_2606_ = 0;
v___x_2607_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v_modified_2608_ = l_Lean_Expr_isConstOf(v_x_2513_, v___x_2607_);
if (v_modified_2608_ == 0)
{
v_args_2583_ = v_x_2514_;
v_modified_2584_ = v_modified_2606_;
v___y_2585_ = v___y_2599_;
v___y_2586_ = v___y_2600_;
v___y_2587_ = v___y_2601_;
v___y_2588_ = v___y_2602_;
v___y_2589_ = v___y_2603_;
v___y_2590_ = v___y_2604_;
v___y_2591_ = v___y_2605_;
goto v___jp_2582_;
}
else
{
lean_object* v___x_2609_; 
lean_inc_ref(v_x_2514_);
v___x_2609_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_normOfNatArgs_x3f___redArg(v_x_2514_, v___y_2603_);
if (lean_obj_tag(v___x_2609_) == 0)
{
lean_object* v_a_2610_; 
v_a_2610_ = lean_ctor_get(v___x_2609_, 0);
lean_inc(v_a_2610_);
lean_dec_ref_known(v___x_2609_, 1);
if (lean_obj_tag(v_a_2610_) == 0)
{
v_args_2583_ = v_x_2514_;
v_modified_2584_ = v_modified_2606_;
v___y_2585_ = v___y_2599_;
v___y_2586_ = v___y_2600_;
v___y_2587_ = v___y_2601_;
v___y_2588_ = v___y_2602_;
v___y_2589_ = v___y_2603_;
v___y_2590_ = v___y_2604_;
v___y_2591_ = v___y_2605_;
goto v___jp_2582_;
}
else
{
lean_object* v_val_2611_; 
lean_dec_ref(v_x_2514_);
v_val_2611_ = lean_ctor_get(v_a_2610_, 0);
lean_inc(v_val_2611_);
lean_dec_ref_known(v_a_2610_, 1);
v_args_2583_ = v_val_2611_;
v_modified_2584_ = v_modified_2608_;
v___y_2585_ = v___y_2599_;
v___y_2586_ = v___y_2600_;
v___y_2587_ = v___y_2601_;
v___y_2588_ = v___y_2602_;
v___y_2589_ = v___y_2603_;
v___y_2590_ = v___y_2604_;
v___y_2591_ = v___y_2605_;
goto v___jp_2582_;
}
}
else
{
lean_object* v_a_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2619_; 
lean_dec_ref(v_x_2514_);
lean_dec_ref(v_x_2513_);
lean_dec_ref(v_e_2512_);
v_a_2612_ = lean_ctor_get(v___x_2609_, 0);
v_isSharedCheck_2619_ = !lean_is_exclusive(v___x_2609_);
if (v_isSharedCheck_2619_ == 0)
{
v___x_2614_ = v___x_2609_;
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_a_2612_);
lean_dec(v___x_2609_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2619_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
lean_object* v___x_2617_; 
if (v_isShared_2615_ == 0)
{
v___x_2617_ = v___x_2614_;
goto v_reusejp_2616_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_a_2612_);
v___x_2617_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2616_;
}
v_reusejp_2616_:
{
return v___x_2617_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(lean_object* v_e_2659_, uint8_t v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_, lean_object* v_a_2666_){
_start:
{
lean_object* v_dummy_2668_; lean_object* v_nargs_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; 
v_dummy_2668_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg___closed__0);
v_nargs_2669_ = l_Lean_Expr_getAppNumArgs(v_e_2659_);
lean_inc(v_nargs_2669_);
v___x_2670_ = lean_mk_array(v_nargs_2669_, v_dummy_2668_);
v___x_2671_ = lean_unsigned_to_nat(1u);
v___x_2672_ = lean_nat_sub(v_nargs_2669_, v___x_2671_);
lean_dec(v_nargs_2669_);
lean_inc_ref(v_e_2659_);
v___x_2673_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13(v_e_2659_, v_e_2659_, v___x_2670_, v___x_2672_, v_a_2660_, v_a_2661_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_, v_a_2666_);
return v___x_2673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(lean_object* v_e_2674_, uint8_t v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_){
_start:
{
uint8_t v___x_2703_; 
v___x_2703_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isNatArithApp(v_e_2674_);
if (v___x_2703_ == 0)
{
lean_object* v_f_2704_; 
v_f_2704_ = l_Lean_Expr_getAppFn(v_e_2674_);
if (lean_obj_tag(v_f_2704_) == 4)
{
lean_object* v_declName_2705_; lean_object* v___x_2706_; uint8_t v___x_2707_; 
v_declName_2705_ = lean_ctor_get(v_f_2704_, 0);
lean_inc(v_declName_2705_);
lean_dec_ref_known(v_f_2704_, 2);
v___x_2706_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__2));
v___x_2707_ = lean_name_eq(v_declName_2705_, v___x_2706_);
if (v___x_2707_ == 0)
{
lean_object* v___x_2708_; uint8_t v___x_2709_; 
v___x_2708_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__6));
v___x_2709_ = lean_name_eq(v_declName_2705_, v___x_2708_);
if (v___x_2709_ == 0)
{
lean_object* v___x_2710_; uint8_t v___x_2711_; 
v___x_2710_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__4));
v___x_2711_ = lean_name_eq(v_declName_2705_, v___x_2710_);
if (v___x_2711_ == 0)
{
lean_object* v___x_2712_; uint8_t v___x_2713_; 
v___x_2712_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_getNestedNatValue_x3f___closed__2));
v___x_2713_ = lean_name_eq(v_declName_2705_, v___x_2712_);
if (v___x_2713_ == 0)
{
lean_object* v___x_2714_; uint8_t v___x_2715_; 
v___x_2714_ = ((lean_object*)(l_Lean_Meta_Sym_Canon_normNumLit_x3f___closed__1));
v___x_2715_ = lean_name_eq(v_declName_2705_, v___x_2714_);
if (v___x_2715_ == 0)
{
lean_object* v___x_2716_; 
v___x_2716_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_2705_, v_a_2681_);
if (lean_obj_tag(v___x_2716_) == 0)
{
lean_object* v_a_2717_; lean_object* v___x_2719_; uint8_t v_isShared_2720_; uint8_t v_isSharedCheck_2746_; 
v_a_2717_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2746_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2746_ == 0)
{
v___x_2719_ = v___x_2716_;
v_isShared_2720_ = v_isSharedCheck_2746_;
goto v_resetjp_2718_;
}
else
{
lean_inc(v_a_2717_);
lean_dec(v___x_2716_);
v___x_2719_ = lean_box(0);
v_isShared_2720_ = v_isSharedCheck_2746_;
goto v_resetjp_2718_;
}
v_resetjp_2718_:
{
if (lean_obj_tag(v_a_2717_) == 0)
{
lean_object* v___x_2722_; 
if (v_isShared_2720_ == 0)
{
lean_ctor_set(v___x_2719_, 0, v_e_2674_);
v___x_2722_ = v___x_2719_;
goto v_reusejp_2721_;
}
else
{
lean_object* v_reuseFailAlloc_2723_; 
v_reuseFailAlloc_2723_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2723_, 0, v_e_2674_);
v___x_2722_ = v_reuseFailAlloc_2723_;
goto v_reusejp_2721_;
}
v_reusejp_2721_:
{
return v___x_2722_;
}
}
else
{
lean_object* v_val_2724_; lean_object* v___x_2725_; 
lean_del_object(v___x_2719_);
v_val_2724_ = lean_ctor_get(v_a_2717_, 0);
lean_inc(v_val_2724_);
lean_dec_ref_known(v_a_2717_, 1);
lean_inc_ref(v_e_2674_);
v___x_2725_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_reduceProjFn_x3f___redArg(v_val_2724_, v_e_2674_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_);
lean_dec(v_val_2724_);
if (lean_obj_tag(v___x_2725_) == 0)
{
lean_object* v_a_2726_; lean_object* v___x_2728_; uint8_t v_isShared_2729_; uint8_t v_isSharedCheck_2737_; 
v_a_2726_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2737_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2737_ == 0)
{
v___x_2728_ = v___x_2725_;
v_isShared_2729_ = v_isSharedCheck_2737_;
goto v_resetjp_2727_;
}
else
{
lean_inc(v_a_2726_);
lean_dec(v___x_2725_);
v___x_2728_ = lean_box(0);
v_isShared_2729_ = v_isSharedCheck_2737_;
goto v_resetjp_2727_;
}
v_resetjp_2727_:
{
if (lean_obj_tag(v_a_2726_) == 0)
{
lean_object* v___x_2731_; 
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 0, v_e_2674_);
v___x_2731_ = v___x_2728_;
goto v_reusejp_2730_;
}
else
{
lean_object* v_reuseFailAlloc_2732_; 
v_reuseFailAlloc_2732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2732_, 0, v_e_2674_);
v___x_2731_ = v_reuseFailAlloc_2732_;
goto v_reusejp_2730_;
}
v_reusejp_2730_:
{
return v___x_2731_;
}
}
else
{
lean_object* v_val_2733_; lean_object* v___x_2735_; 
lean_dec_ref(v_e_2674_);
v_val_2733_ = lean_ctor_get(v_a_2726_, 0);
lean_inc(v_val_2733_);
lean_dec_ref_known(v_a_2726_, 1);
if (v_isShared_2729_ == 0)
{
lean_ctor_set(v___x_2728_, 0, v_val_2733_);
v___x_2735_ = v___x_2728_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v_val_2733_);
v___x_2735_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
return v___x_2735_;
}
}
}
}
else
{
lean_object* v_a_2738_; lean_object* v___x_2740_; uint8_t v_isShared_2741_; uint8_t v_isSharedCheck_2745_; 
lean_dec_ref(v_e_2674_);
v_a_2738_ = lean_ctor_get(v___x_2725_, 0);
v_isSharedCheck_2745_ = !lean_is_exclusive(v___x_2725_);
if (v_isSharedCheck_2745_ == 0)
{
v___x_2740_ = v___x_2725_;
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
else
{
lean_inc(v_a_2738_);
lean_dec(v___x_2725_);
v___x_2740_ = lean_box(0);
v_isShared_2741_ = v_isSharedCheck_2745_;
goto v_resetjp_2739_;
}
v_resetjp_2739_:
{
lean_object* v___x_2743_; 
if (v_isShared_2741_ == 0)
{
v___x_2743_ = v___x_2740_;
goto v_reusejp_2742_;
}
else
{
lean_object* v_reuseFailAlloc_2744_; 
v_reuseFailAlloc_2744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2744_, 0, v_a_2738_);
v___x_2743_ = v_reuseFailAlloc_2744_;
goto v_reusejp_2742_;
}
v_reusejp_2742_:
{
return v___x_2743_;
}
}
}
}
}
}
else
{
lean_object* v_a_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2754_; 
lean_dec_ref(v_e_2674_);
v_a_2747_ = lean_ctor_get(v___x_2716_, 0);
v_isSharedCheck_2754_ = !lean_is_exclusive(v___x_2716_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2749_ = v___x_2716_;
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_a_2747_);
lean_dec(v___x_2716_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
lean_object* v___x_2752_; 
if (v_isShared_2750_ == 0)
{
v___x_2752_ = v___x_2749_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v_a_2747_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
}
else
{
lean_dec(v_declName_2705_);
goto v___jp_2683_;
}
}
else
{
lean_dec(v_declName_2705_);
goto v___jp_2683_;
}
}
else
{
lean_dec(v_declName_2705_);
goto v___jp_2683_;
}
}
else
{
lean_dec(v_declName_2705_);
goto v___jp_2683_;
}
}
else
{
lean_dec(v_declName_2705_);
goto v___jp_2683_;
}
}
else
{
lean_object* v___x_2755_; 
lean_dec_ref(v_f_2704_);
v___x_2755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2755_, 0, v_e_2674_);
return v___x_2755_;
}
}
else
{
lean_object* v___x_2756_; lean_object* v___x_2757_; 
lean_inc_ref(v_e_2674_);
v___x_2756_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_evalNat_x3f___boxed), 8, 1);
lean_closure_set(v___x_2756_, 0, v_e_2674_);
v___x_2757_ = l_Lean_Meta_Sym_SymM_run___redArg(v___x_2756_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_);
if (lean_obj_tag(v___x_2757_) == 0)
{
lean_object* v_a_2758_; lean_object* v___x_2760_; uint8_t v_isShared_2761_; uint8_t v_isSharedCheck_2791_; 
v_a_2758_ = lean_ctor_get(v___x_2757_, 0);
v_isSharedCheck_2791_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2791_ == 0)
{
v___x_2760_ = v___x_2757_;
v_isShared_2761_ = v_isSharedCheck_2791_;
goto v_resetjp_2759_;
}
else
{
lean_inc(v_a_2758_);
lean_dec(v___x_2757_);
v___x_2760_ = lean_box(0);
v_isShared_2761_ = v_isSharedCheck_2791_;
goto v_resetjp_2759_;
}
v_resetjp_2759_:
{
if (lean_obj_tag(v_a_2758_) == 0)
{
lean_object* v___x_2762_; 
lean_del_object(v___x_2760_);
lean_inc_ref(v_e_2674_);
v___x_2762_ = l_Lean_Meta_Sym_Arith_isOffset_x3f(v_e_2674_, v_a_2676_, v_a_2677_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_);
if (lean_obj_tag(v___x_2762_) == 0)
{
lean_object* v_a_2763_; lean_object* v___x_2765_; uint8_t v_isShared_2766_; uint8_t v_isSharedCheck_2777_; 
v_a_2763_ = lean_ctor_get(v___x_2762_, 0);
v_isSharedCheck_2777_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2777_ == 0)
{
v___x_2765_ = v___x_2762_;
v_isShared_2766_ = v_isSharedCheck_2777_;
goto v_resetjp_2764_;
}
else
{
lean_inc(v_a_2763_);
lean_dec(v___x_2762_);
v___x_2765_ = lean_box(0);
v_isShared_2766_ = v_isSharedCheck_2777_;
goto v_resetjp_2764_;
}
v_resetjp_2764_:
{
if (lean_obj_tag(v_a_2763_) == 0)
{
lean_object* v___x_2768_; 
if (v_isShared_2766_ == 0)
{
lean_ctor_set(v___x_2765_, 0, v_e_2674_);
v___x_2768_ = v___x_2765_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v_e_2674_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
else
{
lean_object* v_val_2770_; lean_object* v_fst_2771_; lean_object* v_snd_2772_; lean_object* v___x_2773_; lean_object* v___x_2775_; 
lean_dec_ref(v_e_2674_);
v_val_2770_ = lean_ctor_get(v_a_2763_, 0);
lean_inc(v_val_2770_);
lean_dec_ref_known(v_a_2763_, 1);
v_fst_2771_ = lean_ctor_get(v_val_2770_, 0);
lean_inc(v_fst_2771_);
v_snd_2772_ = lean_ctor_get(v_val_2770_, 1);
lean_inc(v_snd_2772_);
lean_dec(v_val_2770_);
v___x_2773_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_mkOffset(v_fst_2771_, v_snd_2772_);
if (v_isShared_2766_ == 0)
{
lean_ctor_set(v___x_2765_, 0, v___x_2773_);
v___x_2775_ = v___x_2765_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2776_; 
v_reuseFailAlloc_2776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2776_, 0, v___x_2773_);
v___x_2775_ = v_reuseFailAlloc_2776_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
return v___x_2775_;
}
}
}
}
else
{
lean_object* v_a_2778_; lean_object* v___x_2780_; uint8_t v_isShared_2781_; uint8_t v_isSharedCheck_2785_; 
lean_dec_ref(v_e_2674_);
v_a_2778_ = lean_ctor_get(v___x_2762_, 0);
v_isSharedCheck_2785_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2785_ == 0)
{
v___x_2780_ = v___x_2762_;
v_isShared_2781_ = v_isSharedCheck_2785_;
goto v_resetjp_2779_;
}
else
{
lean_inc(v_a_2778_);
lean_dec(v___x_2762_);
v___x_2780_ = lean_box(0);
v_isShared_2781_ = v_isSharedCheck_2785_;
goto v_resetjp_2779_;
}
v_resetjp_2779_:
{
lean_object* v___x_2783_; 
if (v_isShared_2781_ == 0)
{
v___x_2783_ = v___x_2780_;
goto v_reusejp_2782_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v_a_2778_);
v___x_2783_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2782_;
}
v_reusejp_2782_:
{
return v___x_2783_;
}
}
}
}
else
{
lean_object* v_val_2786_; lean_object* v___x_2787_; lean_object* v___x_2789_; 
lean_dec_ref(v_e_2674_);
v_val_2786_ = lean_ctor_get(v_a_2758_, 0);
lean_inc(v_val_2786_);
lean_dec_ref_known(v_a_2758_, 1);
v___x_2787_ = l_Lean_mkNatLit(v_val_2786_);
if (v_isShared_2761_ == 0)
{
lean_ctor_set(v___x_2760_, 0, v___x_2787_);
v___x_2789_ = v___x_2760_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v___x_2787_);
v___x_2789_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
return v___x_2789_;
}
}
}
}
else
{
lean_object* v_a_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2799_; 
lean_dec_ref(v_e_2674_);
v_a_2792_ = lean_ctor_get(v___x_2757_, 0);
v_isSharedCheck_2799_ = !lean_is_exclusive(v___x_2757_);
if (v_isSharedCheck_2799_ == 0)
{
v___x_2794_ = v___x_2757_;
v_isShared_2795_ = v_isSharedCheck_2799_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_a_2792_);
lean_dec(v___x_2757_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2799_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v___x_2797_; 
if (v_isShared_2795_ == 0)
{
v___x_2797_ = v___x_2794_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v_a_2792_);
v___x_2797_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
return v___x_2797_;
}
}
}
}
v___jp_2683_:
{
lean_object* v___x_2684_; 
lean_inc_ref(v_e_2674_);
v___x_2684_ = l_Lean_Meta_Sym_Canon_normNumLit_x3f(v_e_2674_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_);
if (lean_obj_tag(v___x_2684_) == 0)
{
lean_object* v_a_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2694_; 
v_a_2685_ = lean_ctor_get(v___x_2684_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2684_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2687_ = v___x_2684_;
v_isShared_2688_ = v_isSharedCheck_2694_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_a_2685_);
lean_dec(v___x_2684_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2694_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
if (lean_obj_tag(v_a_2685_) == 0)
{
lean_object* v___x_2690_; 
if (v_isShared_2688_ == 0)
{
lean_ctor_set(v___x_2687_, 0, v_e_2674_);
v___x_2690_ = v___x_2687_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v_e_2674_);
v___x_2690_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
return v___x_2690_;
}
}
else
{
lean_object* v_val_2692_; lean_object* v___x_2693_; 
lean_del_object(v___x_2687_);
lean_dec_ref(v_e_2674_);
v_val_2692_ = lean_ctor_get(v_a_2685_, 0);
lean_inc(v_val_2692_);
lean_dec_ref_known(v_a_2685_, 1);
v___x_2693_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2692_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_, v_a_2679_, v_a_2680_, v_a_2681_);
return v___x_2693_;
}
}
}
else
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2702_; 
lean_dec_ref(v_e_2674_);
v_a_2695_ = lean_ctor_get(v___x_2684_, 0);
v_isSharedCheck_2702_ = !lean_is_exclusive(v___x_2684_);
if (v_isSharedCheck_2702_ == 0)
{
v___x_2697_ = v___x_2684_;
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v___x_2684_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v___x_2700_; 
if (v_isShared_2698_ == 0)
{
v___x_2700_ = v___x_2697_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_a_2695_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(lean_object* v_e_2800_, uint8_t v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_){
_start:
{
lean_object* v___x_2809_; 
v___x_2809_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_2800_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_);
if (lean_obj_tag(v___x_2809_) == 0)
{
lean_object* v_a_2810_; lean_object* v___x_2811_; 
v_a_2810_ = lean_ctor_get(v___x_2809_, 0);
lean_inc(v_a_2810_);
lean_dec_ref_known(v___x_2809_, 1);
v___x_2811_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(v_a_2810_, v_a_2801_, v_a_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_, v_a_2807_);
return v___x_2811_;
}
else
{
return v___x_2809_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(lean_object* v_e_2812_, uint8_t v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_){
_start:
{
lean_object* v___x_2821_; 
v___x_2821_ = l_Lean_Meta_reduceMatcher_x3f(v_e_2812_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
if (lean_obj_tag(v___x_2821_) == 0)
{
lean_object* v_a_2822_; 
v_a_2822_ = lean_ctor_get(v___x_2821_, 0);
lean_inc(v_a_2822_);
lean_dec_ref_known(v___x_2821_, 1);
if (lean_obj_tag(v_a_2822_) == 0)
{
lean_object* v_val_2823_; lean_object* v___x_2824_; 
lean_dec_ref(v_e_2812_);
v_val_2823_ = lean_ctor_get(v_a_2822_, 0);
lean_inc_ref(v_val_2823_);
lean_dec_ref_known(v_a_2822_, 1);
v___x_2824_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2823_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
return v___x_2824_;
}
else
{
lean_object* v___x_2825_; 
lean_dec(v_a_2822_);
v___x_2825_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
if (lean_obj_tag(v___x_2825_) == 0)
{
lean_object* v_a_2826_; lean_object* v___x_2827_; 
v_a_2826_ = lean_ctor_get(v___x_2825_, 0);
lean_inc(v_a_2826_);
lean_dec_ref_known(v___x_2825_, 1);
v___x_2827_ = l_Lean_Meta_reduceMatcher_x3f(v_a_2826_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
if (lean_obj_tag(v___x_2827_) == 0)
{
lean_object* v_a_2828_; lean_object* v___x_2830_; uint8_t v_isShared_2831_; uint8_t v_isSharedCheck_2837_; 
v_a_2828_ = lean_ctor_get(v___x_2827_, 0);
v_isSharedCheck_2837_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2837_ == 0)
{
v___x_2830_ = v___x_2827_;
v_isShared_2831_ = v_isSharedCheck_2837_;
goto v_resetjp_2829_;
}
else
{
lean_inc(v_a_2828_);
lean_dec(v___x_2827_);
v___x_2830_ = lean_box(0);
v_isShared_2831_ = v_isSharedCheck_2837_;
goto v_resetjp_2829_;
}
v_resetjp_2829_:
{
if (lean_obj_tag(v_a_2828_) == 0)
{
lean_object* v_val_2832_; lean_object* v___x_2833_; 
lean_del_object(v___x_2830_);
lean_dec(v_a_2826_);
v_val_2832_ = lean_ctor_get(v_a_2828_, 0);
lean_inc_ref(v_val_2832_);
lean_dec_ref_known(v_a_2828_, 1);
v___x_2833_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_val_2832_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_);
return v___x_2833_;
}
else
{
lean_object* v___x_2835_; 
lean_dec(v_a_2828_);
if (v_isShared_2831_ == 0)
{
lean_ctor_set(v___x_2830_, 0, v_a_2826_);
v___x_2835_ = v___x_2830_;
goto v_reusejp_2834_;
}
else
{
lean_object* v_reuseFailAlloc_2836_; 
v_reuseFailAlloc_2836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2836_, 0, v_a_2826_);
v___x_2835_ = v_reuseFailAlloc_2836_;
goto v_reusejp_2834_;
}
v_reusejp_2834_:
{
return v___x_2835_;
}
}
}
}
else
{
lean_object* v_a_2838_; lean_object* v___x_2840_; uint8_t v_isShared_2841_; uint8_t v_isSharedCheck_2845_; 
lean_dec(v_a_2826_);
v_a_2838_ = lean_ctor_get(v___x_2827_, 0);
v_isSharedCheck_2845_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2845_ == 0)
{
v___x_2840_ = v___x_2827_;
v_isShared_2841_ = v_isSharedCheck_2845_;
goto v_resetjp_2839_;
}
else
{
lean_inc(v_a_2838_);
lean_dec(v___x_2827_);
v___x_2840_ = lean_box(0);
v_isShared_2841_ = v_isSharedCheck_2845_;
goto v_resetjp_2839_;
}
v_resetjp_2839_:
{
lean_object* v___x_2843_; 
if (v_isShared_2841_ == 0)
{
v___x_2843_ = v___x_2840_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_a_2838_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
return v___x_2843_;
}
}
}
}
else
{
return v___x_2825_;
}
}
}
else
{
lean_object* v_a_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2853_; 
lean_dec_ref(v_e_2812_);
v_a_2846_ = lean_ctor_get(v___x_2821_, 0);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2821_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2848_ = v___x_2821_;
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_a_2846_);
lean_dec(v___x_2821_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2853_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
lean_object* v___x_2851_; 
if (v_isShared_2849_ == 0)
{
v___x_2851_ = v___x_2848_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v_a_2846_);
v___x_2851_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
return v___x_2851_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(lean_object* v_e_2860_, uint8_t v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_){
_start:
{
uint8_t v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; lean_object* v___y_2876_; lean_object* v___x_2879_; 
lean_inc_ref(v_e_2860_);
v___x_2879_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2860_, v_a_2865_);
if (lean_obj_tag(v___x_2879_) == 0)
{
lean_object* v_a_2880_; lean_object* v___x_2881_; uint8_t v___x_2882_; 
v_a_2880_ = lean_ctor_get(v___x_2879_, 0);
lean_inc(v_a_2880_);
lean_dec_ref_known(v___x_2879_, 1);
v___x_2881_ = l_Lean_Expr_cleanupAnnotations(v_a_2880_);
lean_dec(v_a_2880_);
v___x_2882_ = l_Lean_Expr_isApp(v___x_2881_);
if (v___x_2882_ == 0)
{
lean_dec_ref(v___x_2881_);
v___y_2870_ = v_a_2861_;
v___y_2871_ = v_a_2862_;
v___y_2872_ = v_a_2863_;
v___y_2873_ = v_a_2864_;
v___y_2874_ = v_a_2865_;
v___y_2875_ = v_a_2866_;
v___y_2876_ = v_a_2867_;
goto v___jp_2869_;
}
else
{
lean_object* v___x_2883_; uint8_t v___x_2884_; 
v___x_2883_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2881_);
v___x_2884_ = l_Lean_Expr_isApp(v___x_2883_);
if (v___x_2884_ == 0)
{
lean_dec_ref(v___x_2883_);
lean_dec_ref(v___x_2881_);
v___y_2870_ = v_a_2861_;
v___y_2871_ = v_a_2862_;
v___y_2872_ = v_a_2863_;
v___y_2873_ = v_a_2864_;
v___y_2874_ = v_a_2865_;
v___y_2875_ = v_a_2866_;
v___y_2876_ = v_a_2867_;
goto v___jp_2869_;
}
else
{
lean_object* v___x_2885_; lean_object* v___x_2886_; uint8_t v___x_2887_; 
v___x_2885_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2883_);
v___x_2886_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___closed__2));
v___x_2887_ = l_Lean_Expr_isConstOf(v___x_2885_, v___x_2886_);
if (v___x_2887_ == 0)
{
lean_dec_ref(v___x_2885_);
lean_dec_ref(v___x_2883_);
lean_dec_ref(v___x_2881_);
v___y_2870_ = v_a_2861_;
v___y_2871_ = v_a_2862_;
v___y_2872_ = v_a_2863_;
v___y_2873_ = v_a_2864_;
v___y_2874_ = v_a_2865_;
v___y_2875_ = v_a_2866_;
v___y_2876_ = v_a_2867_;
goto v___jp_2869_;
}
else
{
lean_object* v_arg_2888_; lean_object* v_arg_2889_; lean_object* v___x_2890_; 
v_arg_2888_ = lean_ctor_get(v___x_2881_, 1);
lean_inc_ref(v_arg_2888_);
lean_dec_ref(v___x_2881_);
v_arg_2889_ = lean_ctor_get(v___x_2883_, 1);
lean_inc_ref(v_arg_2889_);
lean_dec_ref(v___x_2883_);
v___x_2890_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v___x_2885_, v_arg_2889_, v_arg_2888_, v_e_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_, v_a_2867_);
return v___x_2890_;
}
}
}
}
else
{
lean_dec_ref(v_e_2860_);
return v___x_2879_;
}
v___jp_2869_:
{
uint8_t v___x_2877_; lean_object* v___x_2878_; 
v___x_2877_ = 0;
v___x_2878_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v_e_2860_, v___x_2877_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_);
return v___x_2878_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(lean_object* v_f_2891_, lean_object* v_00_u03b1_2892_, lean_object* v_c_2893_, lean_object* v_inst_2894_, lean_object* v_a_2895_, lean_object* v_b_2896_, uint8_t v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_, lean_object* v_a_2903_){
_start:
{
lean_object* v___x_2905_; 
v___x_2905_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_c_2893_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
if (lean_obj_tag(v___x_2905_) == 0)
{
lean_object* v_a_2906_; uint8_t v___x_2907_; 
v_a_2906_ = lean_ctor_get(v___x_2905_, 0);
lean_inc(v_a_2906_);
lean_dec_ref_known(v___x_2905_, 1);
v___x_2907_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isTrueCond(v_a_2906_);
if (v___x_2907_ == 0)
{
uint8_t v___x_2908_; 
v___x_2908_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_isFalseCond(v_a_2906_);
if (v___x_2908_ == 0)
{
lean_object* v___x_2909_; 
v___x_2909_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_00_u03b1_2892_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
if (lean_obj_tag(v___x_2909_) == 0)
{
lean_object* v_a_2910_; lean_object* v___x_2911_; 
v_a_2910_ = lean_ctor_get(v___x_2909_, 0);
lean_inc(v_a_2910_);
lean_dec_ref_known(v___x_2909_, 1);
v___x_2911_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(v_inst_2894_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
if (lean_obj_tag(v___x_2911_) == 0)
{
lean_object* v_a_2912_; lean_object* v___x_2913_; 
v_a_2912_ = lean_ctor_get(v___x_2911_, 0);
lean_inc(v_a_2912_);
lean_dec_ref_known(v___x_2911_, 1);
v___x_2913_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2895_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
if (lean_obj_tag(v___x_2913_) == 0)
{
lean_object* v_a_2914_; lean_object* v___x_2915_; 
v_a_2914_ = lean_ctor_get(v___x_2913_, 0);
lean_inc(v_a_2914_);
lean_dec_ref_known(v___x_2913_, 1);
v___x_2915_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2896_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
if (lean_obj_tag(v___x_2915_) == 0)
{
lean_object* v_a_2916_; lean_object* v___x_2918_; uint8_t v_isShared_2919_; uint8_t v_isSharedCheck_2924_; 
v_a_2916_ = lean_ctor_get(v___x_2915_, 0);
v_isSharedCheck_2924_ = !lean_is_exclusive(v___x_2915_);
if (v_isSharedCheck_2924_ == 0)
{
v___x_2918_ = v___x_2915_;
v_isShared_2919_ = v_isSharedCheck_2924_;
goto v_resetjp_2917_;
}
else
{
lean_inc(v_a_2916_);
lean_dec(v___x_2915_);
v___x_2918_ = lean_box(0);
v_isShared_2919_ = v_isSharedCheck_2924_;
goto v_resetjp_2917_;
}
v_resetjp_2917_:
{
lean_object* v___x_2920_; lean_object* v___x_2922_; 
v___x_2920_ = l_Lean_mkApp5(v_f_2891_, v_a_2910_, v_a_2906_, v_a_2912_, v_a_2914_, v_a_2916_);
if (v_isShared_2919_ == 0)
{
lean_ctor_set(v___x_2918_, 0, v___x_2920_);
v___x_2922_ = v___x_2918_;
goto v_reusejp_2921_;
}
else
{
lean_object* v_reuseFailAlloc_2923_; 
v_reuseFailAlloc_2923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2923_, 0, v___x_2920_);
v___x_2922_ = v_reuseFailAlloc_2923_;
goto v_reusejp_2921_;
}
v_reusejp_2921_:
{
return v___x_2922_;
}
}
}
else
{
lean_dec(v_a_2914_);
lean_dec(v_a_2912_);
lean_dec(v_a_2910_);
lean_dec(v_a_2906_);
lean_dec_ref(v_f_2891_);
return v___x_2915_;
}
}
else
{
lean_dec(v_a_2912_);
lean_dec(v_a_2910_);
lean_dec(v_a_2906_);
lean_dec_ref(v_b_2896_);
lean_dec_ref(v_f_2891_);
return v___x_2913_;
}
}
else
{
lean_dec(v_a_2910_);
lean_dec(v_a_2906_);
lean_dec_ref(v_b_2896_);
lean_dec_ref(v_a_2895_);
lean_dec_ref(v_f_2891_);
return v___x_2911_;
}
}
else
{
lean_dec(v_a_2906_);
lean_dec_ref(v_b_2896_);
lean_dec_ref(v_a_2895_);
lean_dec_ref(v_inst_2894_);
lean_dec_ref(v_f_2891_);
return v___x_2909_;
}
}
else
{
lean_object* v___x_2925_; 
lean_dec(v_a_2906_);
lean_dec_ref(v_a_2895_);
lean_dec_ref(v_inst_2894_);
lean_dec_ref(v_00_u03b1_2892_);
lean_dec_ref(v_f_2891_);
v___x_2925_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2896_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
return v___x_2925_;
}
}
else
{
lean_object* v___x_2926_; 
lean_dec(v_a_2906_);
lean_dec_ref(v_b_2896_);
lean_dec_ref(v_inst_2894_);
lean_dec_ref(v_00_u03b1_2892_);
lean_dec_ref(v_f_2891_);
v___x_2926_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2895_, v_a_2897_, v_a_2898_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_, v_a_2903_);
return v___x_2926_;
}
}
else
{
lean_dec_ref(v_b_2896_);
lean_dec_ref(v_a_2895_);
lean_dec_ref(v_inst_2894_);
lean_dec_ref(v_00_u03b1_2892_);
lean_dec_ref(v_f_2891_);
return v___x_2905_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(lean_object* v_f_2927_, lean_object* v_00_u03b1_2928_, lean_object* v_c_2929_, lean_object* v_a_2930_, lean_object* v_b_2931_, uint8_t v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_, lean_object* v_a_2935_, lean_object* v_a_2936_, lean_object* v_a_2937_, lean_object* v_a_2938_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_c_2929_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
if (lean_obj_tag(v___x_2940_) == 0)
{
lean_object* v_a_2941_; uint8_t v___x_2942_; 
v_a_2941_ = lean_ctor_get(v___x_2940_, 0);
lean_inc(v_a_2941_);
lean_dec_ref_known(v___x_2940_, 1);
v___x_2942_ = l_Lean_Expr_isBoolTrue(v_a_2941_);
if (v___x_2942_ == 0)
{
uint8_t v___x_2943_; 
v___x_2943_ = l_Lean_Expr_isBoolFalse(v_a_2941_);
if (v___x_2943_ == 0)
{
lean_object* v___x_2944_; 
v___x_2944_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_00_u03b1_2928_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
if (lean_obj_tag(v___x_2944_) == 0)
{
lean_object* v_a_2945_; lean_object* v___x_2946_; 
v_a_2945_ = lean_ctor_get(v___x_2944_, 0);
lean_inc(v_a_2945_);
lean_dec_ref_known(v___x_2944_, 1);
v___x_2946_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2930_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
if (lean_obj_tag(v___x_2946_) == 0)
{
lean_object* v_a_2947_; lean_object* v___x_2948_; 
v_a_2947_ = lean_ctor_get(v___x_2946_, 0);
lean_inc(v_a_2947_);
lean_dec_ref_known(v___x_2946_, 1);
v___x_2948_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
if (lean_obj_tag(v___x_2948_) == 0)
{
lean_object* v_a_2949_; lean_object* v___x_2951_; uint8_t v_isShared_2952_; uint8_t v_isSharedCheck_2957_; 
v_a_2949_ = lean_ctor_get(v___x_2948_, 0);
v_isSharedCheck_2957_ = !lean_is_exclusive(v___x_2948_);
if (v_isSharedCheck_2957_ == 0)
{
v___x_2951_ = v___x_2948_;
v_isShared_2952_ = v_isSharedCheck_2957_;
goto v_resetjp_2950_;
}
else
{
lean_inc(v_a_2949_);
lean_dec(v___x_2948_);
v___x_2951_ = lean_box(0);
v_isShared_2952_ = v_isSharedCheck_2957_;
goto v_resetjp_2950_;
}
v_resetjp_2950_:
{
lean_object* v___x_2953_; lean_object* v___x_2955_; 
v___x_2953_ = l_Lean_mkApp4(v_f_2927_, v_a_2945_, v_a_2941_, v_a_2947_, v_a_2949_);
if (v_isShared_2952_ == 0)
{
lean_ctor_set(v___x_2951_, 0, v___x_2953_);
v___x_2955_ = v___x_2951_;
goto v_reusejp_2954_;
}
else
{
lean_object* v_reuseFailAlloc_2956_; 
v_reuseFailAlloc_2956_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2956_, 0, v___x_2953_);
v___x_2955_ = v_reuseFailAlloc_2956_;
goto v_reusejp_2954_;
}
v_reusejp_2954_:
{
return v___x_2955_;
}
}
}
else
{
lean_dec(v_a_2947_);
lean_dec(v_a_2945_);
lean_dec(v_a_2941_);
lean_dec_ref(v_f_2927_);
return v___x_2948_;
}
}
else
{
lean_dec(v_a_2945_);
lean_dec(v_a_2941_);
lean_dec_ref(v_b_2931_);
lean_dec_ref(v_f_2927_);
return v___x_2946_;
}
}
else
{
lean_dec(v_a_2941_);
lean_dec_ref(v_b_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v_f_2927_);
return v___x_2944_;
}
}
else
{
lean_object* v___x_2958_; 
lean_dec(v_a_2941_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v_00_u03b1_2928_);
lean_dec_ref(v_f_2927_);
v___x_2958_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_b_2931_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
return v___x_2958_;
}
}
else
{
lean_object* v___x_2959_; 
lean_dec(v_a_2941_);
lean_dec_ref(v_b_2931_);
lean_dec_ref(v_00_u03b1_2928_);
lean_dec_ref(v_f_2927_);
v___x_2959_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_a_2930_, v_a_2932_, v_a_2933_, v_a_2934_, v_a_2935_, v_a_2936_, v_a_2937_, v_a_2938_);
return v___x_2959_;
}
}
else
{
lean_dec_ref(v_b_2931_);
lean_dec_ref(v_a_2930_);
lean_dec_ref(v_00_u03b1_2928_);
lean_dec_ref(v_f_2927_);
return v___x_2940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(lean_object* v_e_2960_, uint8_t v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v___y_2970_; uint8_t v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; lean_object* v___y_2975_; lean_object* v___y_2976_; lean_object* v___y_2977_; uint8_t v___y_2994_; lean_object* v___y_2995_; lean_object* v___y_2996_; lean_object* v___y_2997_; lean_object* v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___x_3005_; 
lean_inc_ref(v_e_2960_);
v___x_3005_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2960_, v_a_2965_);
if (lean_obj_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; lean_object* v___x_3007_; uint8_t v___x_3008_; 
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_3005_, 1);
v___x_3007_ = l_Lean_Expr_cleanupAnnotations(v_a_3006_);
lean_dec(v_a_3006_);
v___x_3008_ = l_Lean_Expr_isApp(v___x_3007_);
if (v___x_3008_ == 0)
{
lean_dec_ref(v___x_3007_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3009_; uint8_t v___x_3010_; 
v___x_3009_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3007_);
v___x_3010_ = l_Lean_Expr_isApp(v___x_3009_);
if (v___x_3010_ == 0)
{
lean_dec_ref(v___x_3009_);
lean_dec_ref(v___x_3007_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3011_; uint8_t v___x_3012_; 
v___x_3011_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3009_);
v___x_3012_ = l_Lean_Expr_isApp(v___x_3011_);
if (v___x_3012_ == 0)
{
lean_dec_ref(v___x_3011_);
lean_dec_ref(v___x_3009_);
lean_dec_ref(v___x_3007_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3013_; uint8_t v___x_3014_; 
v___x_3013_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3011_);
v___x_3014_ = l_Lean_Expr_isApp(v___x_3013_);
if (v___x_3014_ == 0)
{
lean_dec_ref(v___x_3013_);
lean_dec_ref(v___x_3011_);
lean_dec_ref(v___x_3009_);
lean_dec_ref(v___x_3007_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v_arg_3015_; lean_object* v_arg_3016_; lean_object* v_arg_3017_; lean_object* v_arg_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; uint8_t v___x_3021_; 
v_arg_3015_ = lean_ctor_get(v___x_3007_, 1);
lean_inc_ref(v_arg_3015_);
lean_dec_ref(v___x_3007_);
v_arg_3016_ = lean_ctor_get(v___x_3009_, 1);
lean_inc_ref(v_arg_3016_);
lean_dec_ref(v___x_3009_);
v_arg_3017_ = lean_ctor_get(v___x_3011_, 1);
lean_inc_ref(v_arg_3017_);
lean_dec_ref(v___x_3011_);
v_arg_3018_ = lean_ctor_get(v___x_3013_, 1);
lean_inc_ref(v_arg_3018_);
v___x_3019_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3013_);
lean_dec_ref(v___x_3013_);
v___x_3020_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__1));
v___x_3021_ = l_Lean_Expr_isConstOf(v___x_3019_, v___x_3020_);
if (v___x_3021_ == 0)
{
uint8_t v___x_3022_; 
v___x_3022_ = l_Lean_Expr_isApp(v___x_3019_);
if (v___x_3022_ == 0)
{
lean_dec_ref(v___x_3019_);
lean_dec_ref(v_arg_3018_);
lean_dec_ref(v_arg_3017_);
lean_dec_ref(v_arg_3016_);
lean_dec_ref(v_arg_3015_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v___x_3023_; lean_object* v___x_3024_; uint8_t v___x_3025_; 
v___x_3023_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3019_);
v___x_3024_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___closed__3));
v___x_3025_ = l_Lean_Expr_isConstOf(v___x_3023_, v___x_3024_);
if (v___x_3025_ == 0)
{
lean_dec_ref(v___x_3023_);
lean_dec_ref(v___x_3019_);
lean_dec_ref(v_arg_3018_);
lean_dec_ref(v_arg_3017_);
lean_dec_ref(v_arg_3016_);
lean_dec_ref(v_arg_3015_);
v___y_2994_ = v_a_2961_;
v___y_2995_ = v_a_2962_;
v___y_2996_ = v_a_2963_;
v___y_2997_ = v_a_2964_;
v___y_2998_ = v_a_2965_;
v___y_2999_ = v_a_2966_;
v___y_3000_ = v_a_2967_;
goto v___jp_2993_;
}
else
{
lean_object* v_arg_3026_; lean_object* v___x_3027_; 
lean_dec_ref(v_e_2960_);
v_arg_3026_ = lean_ctor_get(v___x_3019_, 1);
lean_inc_ref(v_arg_3026_);
lean_dec_ref(v___x_3019_);
v___x_3027_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(v___x_3023_, v_arg_3026_, v_arg_3018_, v_arg_3017_, v_arg_3016_, v_arg_3015_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_);
return v___x_3027_;
}
}
}
else
{
lean_object* v___x_3028_; 
lean_dec_ref(v_e_2960_);
v___x_3028_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(v___x_3019_, v_arg_3018_, v_arg_3017_, v_arg_3016_, v_arg_3015_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_);
return v___x_3028_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_e_2960_);
return v___x_3005_;
}
v___jp_2969_:
{
if (lean_obj_tag(v___y_2976_) == 4)
{
lean_object* v_declName_2978_; lean_object* v___x_2979_; 
v_declName_2978_ = lean_ctor_get(v___y_2976_, 0);
lean_inc(v_declName_2978_);
lean_dec_ref_known(v___y_2976_, 2);
v___x_2979_ = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_2978_, v___y_2974_);
if (lean_obj_tag(v___x_2979_) == 0)
{
lean_object* v_a_2980_; uint8_t v___x_2981_; 
v_a_2980_ = lean_ctor_get(v___x_2979_, 0);
lean_inc(v_a_2980_);
lean_dec_ref_known(v___x_2979_, 1);
v___x_2981_ = lean_unbox(v_a_2980_);
lean_dec(v_a_2980_);
if (v___x_2981_ == 0)
{
lean_object* v___x_2982_; 
v___x_2982_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_2960_, v___y_2971_, v___y_2970_, v___y_2975_, v___y_2973_, v___y_2972_, v___y_2977_, v___y_2974_);
return v___x_2982_;
}
else
{
lean_object* v___x_2983_; 
v___x_2983_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(v_e_2960_, v___y_2971_, v___y_2970_, v___y_2975_, v___y_2973_, v___y_2972_, v___y_2977_, v___y_2974_);
return v___x_2983_;
}
}
else
{
lean_object* v_a_2984_; lean_object* v___x_2986_; uint8_t v_isShared_2987_; uint8_t v_isSharedCheck_2991_; 
lean_dec_ref(v_e_2960_);
v_a_2984_ = lean_ctor_get(v___x_2979_, 0);
v_isSharedCheck_2991_ = !lean_is_exclusive(v___x_2979_);
if (v_isSharedCheck_2991_ == 0)
{
v___x_2986_ = v___x_2979_;
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
else
{
lean_inc(v_a_2984_);
lean_dec(v___x_2979_);
v___x_2986_ = lean_box(0);
v_isShared_2987_ = v_isSharedCheck_2991_;
goto v_resetjp_2985_;
}
v_resetjp_2985_:
{
lean_object* v___x_2989_; 
if (v_isShared_2987_ == 0)
{
v___x_2989_ = v___x_2986_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2990_; 
v_reuseFailAlloc_2990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2990_, 0, v_a_2984_);
v___x_2989_ = v_reuseFailAlloc_2990_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
return v___x_2989_;
}
}
}
}
else
{
lean_object* v___x_2992_; 
lean_dec_ref(v___y_2976_);
v___x_2992_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_2960_, v___y_2971_, v___y_2970_, v___y_2975_, v___y_2973_, v___y_2972_, v___y_2977_, v___y_2974_);
return v___x_2992_;
}
}
v___jp_2993_:
{
lean_object* v___x_3001_; uint8_t v___x_3002_; 
v___x_3001_ = l_Lean_Expr_getAppFn(v_e_2960_);
v___x_3002_ = l_Lean_Expr_isLambda(v___x_3001_);
if (v___x_3002_ == 0)
{
v___y_2970_ = v___y_2995_;
v___y_2971_ = v___y_2994_;
v___y_2972_ = v___y_2998_;
v___y_2973_ = v___y_2997_;
v___y_2974_ = v___y_3000_;
v___y_2975_ = v___y_2996_;
v___y_2976_ = v___x_3001_;
v___y_2977_ = v___y_2999_;
goto v___jp_2969_;
}
else
{
if (v___y_2994_ == 0)
{
v___y_2970_ = v___y_2995_;
v___y_2971_ = v___y_2994_;
v___y_2972_ = v___y_2998_;
v___y_2973_ = v___y_2997_;
v___y_2974_ = v___y_3000_;
v___y_2975_ = v___y_2996_;
v___y_2976_ = v___x_3001_;
v___y_2977_ = v___y_2999_;
goto v___jp_2969_;
}
else
{
lean_object* v___x_3003_; lean_object* v___x_3004_; 
lean_dec_ref(v___x_3001_);
v___x_3003_ = l_Lean_Expr_headBeta(v_e_2960_);
v___x_3004_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_3003_, v___y_2994_, v___y_2995_, v___y_2996_, v___y_2997_, v___y_2998_, v___y_2999_, v___y_3000_);
return v___x_3004_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(lean_object* v_fvars_3031_, lean_object* v_body_3032_, lean_object* v_x_3033_, uint8_t v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3042_ = lean_array_push(v_fvars_3031_, v_x_3033_);
v___x_3043_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_3042_, v_body_3032_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
return v___x_3043_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed(lean_object* v_fvars_3044_, lean_object* v_body_3045_, lean_object* v_x_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_){
_start:
{
uint8_t v___y_69789__boxed_3055_; lean_object* v_res_3056_; 
v___y_69789__boxed_3055_ = lean_unbox(v___y_3047_);
v_res_3056_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0(v_fvars_3044_, v_body_3045_, v_x_3046_, v___y_69789__boxed_3055_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec(v___y_3051_);
lean_dec_ref(v___y_3050_);
lean_dec(v___y_3049_);
lean_dec_ref(v___y_3048_);
return v_res_3056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(lean_object* v_fvars_3057_, lean_object* v_e_3058_, uint8_t v_a_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_){
_start:
{
if (lean_obj_tag(v_e_3058_) == 6)
{
lean_object* v_binderName_3067_; lean_object* v_binderType_3068_; lean_object* v_body_3069_; uint8_t v_binderInfo_3070_; lean_object* v___f_3071_; lean_object* v___x_3072_; lean_object* v___x_3073_; 
v_binderName_3067_ = lean_ctor_get(v_e_3058_, 0);
lean_inc(v_binderName_3067_);
v_binderType_3068_ = lean_ctor_get(v_e_3058_, 1);
lean_inc_ref(v_binderType_3068_);
v_body_3069_ = lean_ctor_get(v_e_3058_, 2);
lean_inc_ref(v_body_3069_);
v_binderInfo_3070_ = lean_ctor_get_uint8(v_e_3058_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3058_, 3);
lean_inc_ref(v_fvars_3057_);
v___f_3071_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___lam__0___boxed), 11, 2);
lean_closure_set(v___f_3071_, 0, v_fvars_3057_);
lean_closure_set(v___f_3071_, 1, v_body_3069_);
v___x_3072_ = lean_expr_instantiate_rev(v_binderType_3068_, v_fvars_3057_);
lean_dec_ref(v_fvars_3057_);
lean_dec_ref(v_binderType_3068_);
v___x_3073_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3072_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
if (lean_obj_tag(v___x_3073_) == 0)
{
lean_object* v_a_3074_; uint8_t v___x_3075_; lean_object* v___x_3076_; 
v_a_3074_ = lean_ctor_get(v___x_3073_, 0);
lean_inc(v_a_3074_);
lean_dec_ref_known(v___x_3073_, 1);
v___x_3075_ = 0;
v___x_3076_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(v_binderName_3067_, v_binderInfo_3070_, v_a_3074_, v___f_3071_, v___x_3075_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
return v___x_3076_;
}
else
{
lean_dec_ref(v___f_3071_);
lean_dec(v_binderName_3067_);
return v___x_3073_;
}
}
else
{
lean_object* v___x_3077_; lean_object* v___x_3078_; 
v___x_3077_ = lean_expr_instantiate_rev(v_e_3058_, v_fvars_3057_);
lean_dec_ref(v_e_3058_);
v___x_3078_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_3077_, v_a_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
if (lean_obj_tag(v___x_3078_) == 0)
{
lean_object* v_a_3079_; uint8_t v___x_3080_; uint8_t v___x_3081_; uint8_t v___x_3082_; lean_object* v___x_3083_; 
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
lean_inc(v_a_3079_);
lean_dec_ref_known(v___x_3078_, 1);
v___x_3080_ = 0;
v___x_3081_ = 1;
v___x_3082_ = 1;
v___x_3083_ = l_Lean_Meta_mkLambdaFVars(v_fvars_3057_, v_a_3079_, v___x_3080_, v___x_3081_, v___x_3080_, v___x_3081_, v___x_3082_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_);
lean_dec_ref(v_fvars_3057_);
return v___x_3083_;
}
else
{
lean_dec_ref(v_fvars_3057_);
return v___x_3078_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(lean_object* v_e_3084_, uint8_t v_a_3085_, lean_object* v_a_3086_, lean_object* v_a_3087_, lean_object* v_a_3088_, lean_object* v_a_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_){
_start:
{
if (v_a_3085_ == 0)
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0));
v___x_3094_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_3093_, v_e_3084_, v_a_3085_, v_a_3086_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_);
return v___x_3094_;
}
else
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; 
v___x_3095_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0));
v___x_3096_ = l_Lean_Meta_Sym_etaReduce(v_e_3084_);
lean_dec_ref(v_e_3084_);
v___x_3097_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v___x_3095_, v___x_3096_, v_a_3085_, v_a_3086_, v_a_3087_, v_a_3088_, v_a_3089_, v_a_3090_, v_a_3091_);
return v___x_3097_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(lean_object* v_fvars_3098_, lean_object* v_body_3099_, lean_object* v_x_3100_, uint8_t v___y_3101_, lean_object* v___y_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_){
_start:
{
lean_object* v___x_3109_; lean_object* v___x_3110_; 
v___x_3109_ = lean_array_push(v_fvars_3098_, v_x_3100_);
v___x_3110_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_3109_, v_body_3099_, v___y_3101_, v___y_3102_, v___y_3103_, v___y_3104_, v___y_3105_, v___y_3106_, v___y_3107_);
return v___x_3110_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed(lean_object* v_fvars_3111_, lean_object* v_body_3112_, lean_object* v_x_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_){
_start:
{
uint8_t v___y_69800__boxed_3122_; lean_object* v_res_3123_; 
v___y_69800__boxed_3122_ = lean_unbox(v___y_3114_);
v_res_3123_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0(v_fvars_3111_, v_body_3112_, v_x_3113_, v___y_69800__boxed_3122_, v___y_3115_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_);
lean_dec(v___y_3120_);
lean_dec_ref(v___y_3119_);
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
lean_dec(v___y_3116_);
lean_dec_ref(v___y_3115_);
return v_res_3123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(lean_object* v_fvars_3124_, lean_object* v_e_3125_, uint8_t v_a_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_){
_start:
{
if (lean_obj_tag(v_e_3125_) == 8)
{
lean_object* v_declName_3134_; lean_object* v_type_3135_; lean_object* v_value_3136_; lean_object* v_body_3137_; uint8_t v_nondep_3138_; lean_object* v___f_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; 
v_declName_3134_ = lean_ctor_get(v_e_3125_, 0);
lean_inc(v_declName_3134_);
v_type_3135_ = lean_ctor_get(v_e_3125_, 1);
lean_inc_ref(v_type_3135_);
v_value_3136_ = lean_ctor_get(v_e_3125_, 2);
lean_inc_ref(v_value_3136_);
v_body_3137_ = lean_ctor_get(v_e_3125_, 3);
lean_inc_ref(v_body_3137_);
v_nondep_3138_ = lean_ctor_get_uint8(v_e_3125_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_3125_, 4);
lean_inc_ref(v_fvars_3124_);
v___f_3139_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___lam__0___boxed), 11, 2);
lean_closure_set(v___f_3139_, 0, v_fvars_3124_);
lean_closure_set(v___f_3139_, 1, v_body_3137_);
v___x_3140_ = lean_expr_instantiate_rev(v_type_3135_, v_fvars_3124_);
lean_dec_ref(v_type_3135_);
v___x_3141_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3140_, v_a_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3141_) == 0)
{
lean_object* v_a_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v_a_3142_ = lean_ctor_get(v___x_3141_, 0);
lean_inc(v_a_3142_);
lean_dec_ref_known(v___x_3141_, 1);
v___x_3143_ = lean_expr_instantiate_rev(v_value_3136_, v_fvars_3124_);
lean_dec_ref(v_fvars_3124_);
lean_dec_ref(v_value_3136_);
v___x_3144_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_3143_, v_a_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3144_) == 0)
{
lean_object* v_a_3145_; uint8_t v___x_3146_; lean_object* v___x_3147_; 
v_a_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3144_, 1);
v___x_3146_ = 0;
v___x_3147_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg(v_declName_3134_, v_a_3142_, v_a_3145_, v___f_3139_, v_nondep_3138_, v___x_3146_, v_a_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
return v___x_3147_;
}
else
{
lean_dec(v_a_3142_);
lean_dec_ref(v___f_3139_);
lean_dec(v_declName_3134_);
return v___x_3144_;
}
}
else
{
lean_dec_ref(v___f_3139_);
lean_dec_ref(v_value_3136_);
lean_dec(v_declName_3134_);
lean_dec_ref(v_fvars_3124_);
return v___x_3141_;
}
}
else
{
lean_object* v___x_3148_; lean_object* v___x_3149_; 
v___x_3148_ = lean_expr_instantiate_rev(v_e_3125_, v_fvars_3124_);
lean_dec_ref(v_e_3125_);
v___x_3149_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_3148_, v_a_3126_, v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
if (lean_obj_tag(v___x_3149_) == 0)
{
lean_object* v_a_3150_; uint8_t v___x_3151_; uint8_t v___x_3152_; uint8_t v___x_3153_; lean_object* v___x_3154_; 
v_a_3150_ = lean_ctor_get(v___x_3149_, 0);
lean_inc(v_a_3150_);
lean_dec_ref_known(v___x_3149_, 1);
v___x_3151_ = 1;
v___x_3152_ = 0;
v___x_3153_ = 1;
v___x_3154_ = l_Lean_Meta_mkLetFVars(v_fvars_3124_, v_a_3150_, v___x_3151_, v___x_3152_, v___x_3153_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_);
lean_dec_ref(v_fvars_3124_);
return v___x_3154_;
}
else
{
lean_dec_ref(v_fvars_3124_);
return v___x_3149_;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3(void){
_start:
{
lean_object* v___x_3158_; lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; 
v___x_3158_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__2));
v___x_3159_ = lean_unsigned_to_nat(18u);
v___x_3160_ = lean_unsigned_to_nat(1986u);
v___x_3161_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__1));
v___x_3162_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__0));
v___x_3163_ = l_mkPanicMessageWithDecl(v___x_3162_, v___x_3161_, v___x_3160_, v___x_3159_, v___x_3158_);
return v___x_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(lean_object* v_e_3164_, uint8_t v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_){
_start:
{
lean_object* v___x_3173_; lean_object* v___x_3174_; 
v___x_3173_ = l_Lean_Expr_projExpr_x21(v_e_3164_);
v___x_3174_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v___x_3173_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_);
if (lean_obj_tag(v___x_3174_) == 0)
{
lean_object* v_a_3175_; lean_object* v___y_3177_; 
v_a_3175_ = lean_ctor_get(v___x_3174_, 0);
lean_inc(v_a_3175_);
lean_dec_ref_known(v___x_3174_, 1);
if (lean_obj_tag(v_e_3164_) == 11)
{
lean_object* v_typeName_3199_; lean_object* v_idx_3200_; lean_object* v_struct_3201_; size_t v___x_3202_; size_t v___x_3203_; uint8_t v___x_3204_; 
v_typeName_3199_ = lean_ctor_get(v_e_3164_, 0);
v_idx_3200_ = lean_ctor_get(v_e_3164_, 1);
v_struct_3201_ = lean_ctor_get(v_e_3164_, 2);
v___x_3202_ = lean_ptr_addr(v_struct_3201_);
v___x_3203_ = lean_ptr_addr(v_a_3175_);
v___x_3204_ = lean_usize_dec_eq(v___x_3202_, v___x_3203_);
if (v___x_3204_ == 0)
{
lean_object* v___x_3205_; 
lean_inc(v_idx_3200_);
lean_inc(v_typeName_3199_);
lean_dec_ref_known(v_e_3164_, 3);
v___x_3205_ = l_Lean_Expr_proj___override(v_typeName_3199_, v_idx_3200_, v_a_3175_);
v___y_3177_ = v___x_3205_;
goto v___jp_3176_;
}
else
{
lean_dec(v_a_3175_);
v___y_3177_ = v_e_3164_;
goto v___jp_3176_;
}
}
else
{
lean_object* v___x_3206_; lean_object* v___x_3207_; 
lean_dec(v_a_3175_);
lean_dec_ref(v_e_3164_);
v___x_3206_ = lean_obj_once(&l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3, &l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3_once, _init_l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___closed__3);
v___x_3207_ = l_panic___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj_spec__4(v___x_3206_);
v___y_3177_ = v___x_3207_;
goto v___jp_3176_;
}
v___jp_3176_:
{
lean_object* v___x_3178_; 
lean_inc_ref(v___y_3177_);
v___x_3178_ = l_Lean_Meta_reduceProj_x3f(v___y_3177_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_);
if (lean_obj_tag(v___x_3178_) == 0)
{
lean_object* v_a_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3190_; 
v_a_3179_ = lean_ctor_get(v___x_3178_, 0);
v_isSharedCheck_3190_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3190_ == 0)
{
v___x_3181_ = v___x_3178_;
v_isShared_3182_ = v_isSharedCheck_3190_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_a_3179_);
lean_dec(v___x_3178_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3190_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
if (lean_obj_tag(v_a_3179_) == 0)
{
lean_object* v___x_3184_; 
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 0, v___y_3177_);
v___x_3184_ = v___x_3181_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___y_3177_);
v___x_3184_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
return v___x_3184_;
}
}
else
{
lean_object* v_val_3186_; lean_object* v___x_3188_; 
lean_dec_ref(v___y_3177_);
v_val_3186_ = lean_ctor_get(v_a_3179_, 0);
lean_inc(v_val_3186_);
lean_dec_ref_known(v_a_3179_, 1);
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 0, v_val_3186_);
v___x_3188_ = v___x_3181_;
goto v_reusejp_3187_;
}
else
{
lean_object* v_reuseFailAlloc_3189_; 
v_reuseFailAlloc_3189_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3189_, 0, v_val_3186_);
v___x_3188_ = v_reuseFailAlloc_3189_;
goto v_reusejp_3187_;
}
v_reusejp_3187_:
{
return v___x_3188_;
}
}
}
}
else
{
lean_object* v_a_3191_; lean_object* v___x_3193_; uint8_t v_isShared_3194_; uint8_t v_isSharedCheck_3198_; 
lean_dec_ref(v___y_3177_);
v_a_3191_ = lean_ctor_get(v___x_3178_, 0);
v_isSharedCheck_3198_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3198_ == 0)
{
v___x_3193_ = v___x_3178_;
v_isShared_3194_ = v_isSharedCheck_3198_;
goto v_resetjp_3192_;
}
else
{
lean_inc(v_a_3191_);
lean_dec(v___x_3178_);
v___x_3193_ = lean_box(0);
v_isShared_3194_ = v_isSharedCheck_3198_;
goto v_resetjp_3192_;
}
v_resetjp_3192_:
{
lean_object* v___x_3196_; 
if (v_isShared_3194_ == 0)
{
v___x_3196_ = v___x_3193_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v_a_3191_);
v___x_3196_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
return v___x_3196_;
}
}
}
}
}
else
{
lean_dec_ref(v_e_3164_);
return v___x_3174_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(lean_object* v_e_3208_, uint8_t v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_){
_start:
{
switch(lean_obj_tag(v_e_3208_))
{
case 5:
{
if (v_a_3209_ == 0)
{
lean_object* v___x_3217_; lean_object* v_canon_3218_; lean_object* v_cache_3219_; lean_object* v___x_3220_; 
v___x_3217_ = lean_st_ref_get(v_a_3211_);
v_canon_3218_ = lean_ctor_get(v___x_3217_, 11);
lean_inc_ref(v_canon_3218_);
lean_dec(v___x_3217_);
v_cache_3219_ = lean_ctor_get(v_canon_3218_, 0);
lean_inc_ref(v_cache_3219_);
lean_dec_ref(v_canon_3218_);
v___x_3220_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_3219_, v_e_3208_);
lean_dec_ref(v_cache_3219_);
if (lean_obj_tag(v___x_3220_) == 0)
{
lean_object* v___x_3221_; 
lean_inc_ref(v_e_3208_);
v___x_3221_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3221_) == 0)
{
lean_object* v_a_3222_; lean_object* v___x_3224_; uint8_t v_isShared_3225_; uint8_t v_isSharedCheck_3262_; 
v_a_3222_ = lean_ctor_get(v___x_3221_, 0);
v_isSharedCheck_3262_ = !lean_is_exclusive(v___x_3221_);
if (v_isSharedCheck_3262_ == 0)
{
v___x_3224_ = v___x_3221_;
v_isShared_3225_ = v_isSharedCheck_3262_;
goto v_resetjp_3223_;
}
else
{
lean_inc(v_a_3222_);
lean_dec(v___x_3221_);
v___x_3224_ = lean_box(0);
v_isShared_3225_ = v_isSharedCheck_3262_;
goto v_resetjp_3223_;
}
v_resetjp_3223_:
{
lean_object* v___x_3226_; lean_object* v_canon_3227_; lean_object* v_share_3228_; lean_object* v_maxFVar_3229_; lean_object* v_proofInstInfo_3230_; lean_object* v_proofInstInfoFVar_3231_; lean_object* v_letValue_3232_; lean_object* v_inferType_3233_; lean_object* v_getLevel_3234_; lean_object* v_congrInfo_3235_; lean_object* v_defEqI_3236_; lean_object* v_extensions_3237_; lean_object* v_issues_3238_; lean_object* v_instanceOverrides_3239_; uint8_t v_debug_3240_; lean_object* v___x_3242_; uint8_t v_isShared_3243_; uint8_t v_isSharedCheck_3261_; 
v___x_3226_ = lean_st_ref_take(v_a_3211_);
v_canon_3227_ = lean_ctor_get(v___x_3226_, 11);
v_share_3228_ = lean_ctor_get(v___x_3226_, 0);
v_maxFVar_3229_ = lean_ctor_get(v___x_3226_, 1);
v_proofInstInfo_3230_ = lean_ctor_get(v___x_3226_, 2);
v_proofInstInfoFVar_3231_ = lean_ctor_get(v___x_3226_, 3);
v_letValue_3232_ = lean_ctor_get(v___x_3226_, 4);
v_inferType_3233_ = lean_ctor_get(v___x_3226_, 5);
v_getLevel_3234_ = lean_ctor_get(v___x_3226_, 6);
v_congrInfo_3235_ = lean_ctor_get(v___x_3226_, 7);
v_defEqI_3236_ = lean_ctor_get(v___x_3226_, 8);
v_extensions_3237_ = lean_ctor_get(v___x_3226_, 9);
v_issues_3238_ = lean_ctor_get(v___x_3226_, 10);
v_instanceOverrides_3239_ = lean_ctor_get(v___x_3226_, 12);
v_debug_3240_ = lean_ctor_get_uint8(v___x_3226_, sizeof(void*)*13);
v_isSharedCheck_3261_ = !lean_is_exclusive(v___x_3226_);
if (v_isSharedCheck_3261_ == 0)
{
v___x_3242_ = v___x_3226_;
v_isShared_3243_ = v_isSharedCheck_3261_;
goto v_resetjp_3241_;
}
else
{
lean_inc(v_instanceOverrides_3239_);
lean_inc(v_canon_3227_);
lean_inc(v_issues_3238_);
lean_inc(v_extensions_3237_);
lean_inc(v_defEqI_3236_);
lean_inc(v_congrInfo_3235_);
lean_inc(v_getLevel_3234_);
lean_inc(v_inferType_3233_);
lean_inc(v_letValue_3232_);
lean_inc(v_proofInstInfoFVar_3231_);
lean_inc(v_proofInstInfo_3230_);
lean_inc(v_maxFVar_3229_);
lean_inc(v_share_3228_);
lean_dec(v___x_3226_);
v___x_3242_ = lean_box(0);
v_isShared_3243_ = v_isSharedCheck_3261_;
goto v_resetjp_3241_;
}
v_resetjp_3241_:
{
lean_object* v_cache_3244_; lean_object* v_cacheInType_3245_; lean_object* v___x_3247_; uint8_t v_isShared_3248_; uint8_t v_isSharedCheck_3260_; 
v_cache_3244_ = lean_ctor_get(v_canon_3227_, 0);
v_cacheInType_3245_ = lean_ctor_get(v_canon_3227_, 1);
v_isSharedCheck_3260_ = !lean_is_exclusive(v_canon_3227_);
if (v_isSharedCheck_3260_ == 0)
{
v___x_3247_ = v_canon_3227_;
v_isShared_3248_ = v_isSharedCheck_3260_;
goto v_resetjp_3246_;
}
else
{
lean_inc(v_cacheInType_3245_);
lean_inc(v_cache_3244_);
lean_dec(v_canon_3227_);
v___x_3247_ = lean_box(0);
v_isShared_3248_ = v_isSharedCheck_3260_;
goto v_resetjp_3246_;
}
v_resetjp_3246_:
{
lean_object* v___x_3249_; lean_object* v___x_3251_; 
lean_inc(v_a_3222_);
v___x_3249_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_3244_, v_e_3208_, v_a_3222_);
if (v_isShared_3248_ == 0)
{
lean_ctor_set(v___x_3247_, 0, v___x_3249_);
v___x_3251_ = v___x_3247_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3259_; 
v_reuseFailAlloc_3259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3259_, 0, v___x_3249_);
lean_ctor_set(v_reuseFailAlloc_3259_, 1, v_cacheInType_3245_);
v___x_3251_ = v_reuseFailAlloc_3259_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
lean_object* v___x_3253_; 
if (v_isShared_3243_ == 0)
{
lean_ctor_set(v___x_3242_, 11, v___x_3251_);
v___x_3253_ = v___x_3242_;
goto v_reusejp_3252_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v_share_3228_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_maxFVar_3229_);
lean_ctor_set(v_reuseFailAlloc_3258_, 2, v_proofInstInfo_3230_);
lean_ctor_set(v_reuseFailAlloc_3258_, 3, v_proofInstInfoFVar_3231_);
lean_ctor_set(v_reuseFailAlloc_3258_, 4, v_letValue_3232_);
lean_ctor_set(v_reuseFailAlloc_3258_, 5, v_inferType_3233_);
lean_ctor_set(v_reuseFailAlloc_3258_, 6, v_getLevel_3234_);
lean_ctor_set(v_reuseFailAlloc_3258_, 7, v_congrInfo_3235_);
lean_ctor_set(v_reuseFailAlloc_3258_, 8, v_defEqI_3236_);
lean_ctor_set(v_reuseFailAlloc_3258_, 9, v_extensions_3237_);
lean_ctor_set(v_reuseFailAlloc_3258_, 10, v_issues_3238_);
lean_ctor_set(v_reuseFailAlloc_3258_, 11, v___x_3251_);
lean_ctor_set(v_reuseFailAlloc_3258_, 12, v_instanceOverrides_3239_);
lean_ctor_set_uint8(v_reuseFailAlloc_3258_, sizeof(void*)*13, v_debug_3240_);
v___x_3253_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3252_;
}
v_reusejp_3252_:
{
lean_object* v___x_3254_; lean_object* v___x_3256_; 
v___x_3254_ = lean_st_ref_put(v_a_3211_, v___x_3253_);
if (v_isShared_3225_ == 0)
{
v___x_3256_ = v___x_3224_;
goto v_reusejp_3255_;
}
else
{
lean_object* v_reuseFailAlloc_3257_; 
v_reuseFailAlloc_3257_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3257_, 0, v_a_3222_);
v___x_3256_ = v_reuseFailAlloc_3257_;
goto v_reusejp_3255_;
}
v_reusejp_3255_:
{
return v___x_3256_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 2);
return v___x_3221_;
}
}
else
{
lean_object* v_val_3263_; lean_object* v___x_3265_; uint8_t v_isShared_3266_; uint8_t v_isSharedCheck_3270_; 
lean_dec_ref_known(v_e_3208_, 2);
v_val_3263_ = lean_ctor_get(v___x_3220_, 0);
v_isSharedCheck_3270_ = !lean_is_exclusive(v___x_3220_);
if (v_isSharedCheck_3270_ == 0)
{
v___x_3265_ = v___x_3220_;
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
else
{
lean_inc(v_val_3263_);
lean_dec(v___x_3220_);
v___x_3265_ = lean_box(0);
v_isShared_3266_ = v_isSharedCheck_3270_;
goto v_resetjp_3264_;
}
v_resetjp_3264_:
{
lean_object* v___x_3268_; 
if (v_isShared_3266_ == 0)
{
lean_ctor_set_tag(v___x_3265_, 0);
v___x_3268_ = v___x_3265_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3269_; 
v_reuseFailAlloc_3269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3269_, 0, v_val_3263_);
v___x_3268_ = v_reuseFailAlloc_3269_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
return v___x_3268_;
}
}
}
}
else
{
lean_object* v___x_3271_; lean_object* v_canon_3272_; lean_object* v_cacheInType_3273_; lean_object* v___x_3274_; 
v___x_3271_ = lean_st_ref_get(v_a_3211_);
v_canon_3272_ = lean_ctor_get(v___x_3271_, 11);
lean_inc_ref(v_canon_3272_);
lean_dec(v___x_3271_);
v_cacheInType_3273_ = lean_ctor_get(v_canon_3272_, 1);
lean_inc_ref(v_cacheInType_3273_);
lean_dec_ref(v_canon_3272_);
v___x_3274_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_3273_, v_e_3208_);
lean_dec_ref(v_cacheInType_3273_);
if (lean_obj_tag(v___x_3274_) == 0)
{
lean_object* v___x_3275_; 
lean_inc_ref(v_e_3208_);
v___x_3275_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3275_) == 0)
{
lean_object* v_a_3276_; lean_object* v___x_3278_; uint8_t v_isShared_3279_; uint8_t v_isSharedCheck_3316_; 
v_a_3276_ = lean_ctor_get(v___x_3275_, 0);
v_isSharedCheck_3316_ = !lean_is_exclusive(v___x_3275_);
if (v_isSharedCheck_3316_ == 0)
{
v___x_3278_ = v___x_3275_;
v_isShared_3279_ = v_isSharedCheck_3316_;
goto v_resetjp_3277_;
}
else
{
lean_inc(v_a_3276_);
lean_dec(v___x_3275_);
v___x_3278_ = lean_box(0);
v_isShared_3279_ = v_isSharedCheck_3316_;
goto v_resetjp_3277_;
}
v_resetjp_3277_:
{
lean_object* v___x_3280_; lean_object* v_canon_3281_; lean_object* v_share_3282_; lean_object* v_maxFVar_3283_; lean_object* v_proofInstInfo_3284_; lean_object* v_proofInstInfoFVar_3285_; lean_object* v_letValue_3286_; lean_object* v_inferType_3287_; lean_object* v_getLevel_3288_; lean_object* v_congrInfo_3289_; lean_object* v_defEqI_3290_; lean_object* v_extensions_3291_; lean_object* v_issues_3292_; lean_object* v_instanceOverrides_3293_; uint8_t v_debug_3294_; lean_object* v___x_3296_; uint8_t v_isShared_3297_; uint8_t v_isSharedCheck_3315_; 
v___x_3280_ = lean_st_ref_take(v_a_3211_);
v_canon_3281_ = lean_ctor_get(v___x_3280_, 11);
v_share_3282_ = lean_ctor_get(v___x_3280_, 0);
v_maxFVar_3283_ = lean_ctor_get(v___x_3280_, 1);
v_proofInstInfo_3284_ = lean_ctor_get(v___x_3280_, 2);
v_proofInstInfoFVar_3285_ = lean_ctor_get(v___x_3280_, 3);
v_letValue_3286_ = lean_ctor_get(v___x_3280_, 4);
v_inferType_3287_ = lean_ctor_get(v___x_3280_, 5);
v_getLevel_3288_ = lean_ctor_get(v___x_3280_, 6);
v_congrInfo_3289_ = lean_ctor_get(v___x_3280_, 7);
v_defEqI_3290_ = lean_ctor_get(v___x_3280_, 8);
v_extensions_3291_ = lean_ctor_get(v___x_3280_, 9);
v_issues_3292_ = lean_ctor_get(v___x_3280_, 10);
v_instanceOverrides_3293_ = lean_ctor_get(v___x_3280_, 12);
v_debug_3294_ = lean_ctor_get_uint8(v___x_3280_, sizeof(void*)*13);
v_isSharedCheck_3315_ = !lean_is_exclusive(v___x_3280_);
if (v_isSharedCheck_3315_ == 0)
{
v___x_3296_ = v___x_3280_;
v_isShared_3297_ = v_isSharedCheck_3315_;
goto v_resetjp_3295_;
}
else
{
lean_inc(v_instanceOverrides_3293_);
lean_inc(v_canon_3281_);
lean_inc(v_issues_3292_);
lean_inc(v_extensions_3291_);
lean_inc(v_defEqI_3290_);
lean_inc(v_congrInfo_3289_);
lean_inc(v_getLevel_3288_);
lean_inc(v_inferType_3287_);
lean_inc(v_letValue_3286_);
lean_inc(v_proofInstInfoFVar_3285_);
lean_inc(v_proofInstInfo_3284_);
lean_inc(v_maxFVar_3283_);
lean_inc(v_share_3282_);
lean_dec(v___x_3280_);
v___x_3296_ = lean_box(0);
v_isShared_3297_ = v_isSharedCheck_3315_;
goto v_resetjp_3295_;
}
v_resetjp_3295_:
{
lean_object* v_cache_3298_; lean_object* v_cacheInType_3299_; lean_object* v___x_3301_; uint8_t v_isShared_3302_; uint8_t v_isSharedCheck_3314_; 
v_cache_3298_ = lean_ctor_get(v_canon_3281_, 0);
v_cacheInType_3299_ = lean_ctor_get(v_canon_3281_, 1);
v_isSharedCheck_3314_ = !lean_is_exclusive(v_canon_3281_);
if (v_isSharedCheck_3314_ == 0)
{
v___x_3301_ = v_canon_3281_;
v_isShared_3302_ = v_isSharedCheck_3314_;
goto v_resetjp_3300_;
}
else
{
lean_inc(v_cacheInType_3299_);
lean_inc(v_cache_3298_);
lean_dec(v_canon_3281_);
v___x_3301_ = lean_box(0);
v_isShared_3302_ = v_isSharedCheck_3314_;
goto v_resetjp_3300_;
}
v_resetjp_3300_:
{
lean_object* v___x_3303_; lean_object* v___x_3305_; 
lean_inc(v_a_3276_);
v___x_3303_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_3299_, v_e_3208_, v_a_3276_);
if (v_isShared_3302_ == 0)
{
lean_ctor_set(v___x_3301_, 1, v___x_3303_);
v___x_3305_ = v___x_3301_;
goto v_reusejp_3304_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v_cache_3298_);
lean_ctor_set(v_reuseFailAlloc_3313_, 1, v___x_3303_);
v___x_3305_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3304_;
}
v_reusejp_3304_:
{
lean_object* v___x_3307_; 
if (v_isShared_3297_ == 0)
{
lean_ctor_set(v___x_3296_, 11, v___x_3305_);
v___x_3307_ = v___x_3296_;
goto v_reusejp_3306_;
}
else
{
lean_object* v_reuseFailAlloc_3312_; 
v_reuseFailAlloc_3312_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3312_, 0, v_share_3282_);
lean_ctor_set(v_reuseFailAlloc_3312_, 1, v_maxFVar_3283_);
lean_ctor_set(v_reuseFailAlloc_3312_, 2, v_proofInstInfo_3284_);
lean_ctor_set(v_reuseFailAlloc_3312_, 3, v_proofInstInfoFVar_3285_);
lean_ctor_set(v_reuseFailAlloc_3312_, 4, v_letValue_3286_);
lean_ctor_set(v_reuseFailAlloc_3312_, 5, v_inferType_3287_);
lean_ctor_set(v_reuseFailAlloc_3312_, 6, v_getLevel_3288_);
lean_ctor_set(v_reuseFailAlloc_3312_, 7, v_congrInfo_3289_);
lean_ctor_set(v_reuseFailAlloc_3312_, 8, v_defEqI_3290_);
lean_ctor_set(v_reuseFailAlloc_3312_, 9, v_extensions_3291_);
lean_ctor_set(v_reuseFailAlloc_3312_, 10, v_issues_3292_);
lean_ctor_set(v_reuseFailAlloc_3312_, 11, v___x_3305_);
lean_ctor_set(v_reuseFailAlloc_3312_, 12, v_instanceOverrides_3293_);
lean_ctor_set_uint8(v_reuseFailAlloc_3312_, sizeof(void*)*13, v_debug_3294_);
v___x_3307_ = v_reuseFailAlloc_3312_;
goto v_reusejp_3306_;
}
v_reusejp_3306_:
{
lean_object* v___x_3308_; lean_object* v___x_3310_; 
v___x_3308_ = lean_st_ref_put(v_a_3211_, v___x_3307_);
if (v_isShared_3279_ == 0)
{
v___x_3310_ = v___x_3278_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3311_; 
v_reuseFailAlloc_3311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3311_, 0, v_a_3276_);
v___x_3310_ = v_reuseFailAlloc_3311_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
return v___x_3310_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 2);
return v___x_3275_;
}
}
else
{
lean_object* v_val_3317_; lean_object* v___x_3319_; uint8_t v_isShared_3320_; uint8_t v_isSharedCheck_3324_; 
lean_dec_ref_known(v_e_3208_, 2);
v_val_3317_ = lean_ctor_get(v___x_3274_, 0);
v_isSharedCheck_3324_ = !lean_is_exclusive(v___x_3274_);
if (v_isSharedCheck_3324_ == 0)
{
v___x_3319_ = v___x_3274_;
v_isShared_3320_ = v_isSharedCheck_3324_;
goto v_resetjp_3318_;
}
else
{
lean_inc(v_val_3317_);
lean_dec(v___x_3274_);
v___x_3319_ = lean_box(0);
v_isShared_3320_ = v_isSharedCheck_3324_;
goto v_resetjp_3318_;
}
v_resetjp_3318_:
{
lean_object* v___x_3322_; 
if (v_isShared_3320_ == 0)
{
lean_ctor_set_tag(v___x_3319_, 0);
v___x_3322_ = v___x_3319_;
goto v_reusejp_3321_;
}
else
{
lean_object* v_reuseFailAlloc_3323_; 
v_reuseFailAlloc_3323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3323_, 0, v_val_3317_);
v___x_3322_ = v_reuseFailAlloc_3323_;
goto v_reusejp_3321_;
}
v_reusejp_3321_:
{
return v___x_3322_;
}
}
}
}
}
case 6:
{
if (v_a_3209_ == 0)
{
lean_object* v___x_3325_; lean_object* v_canon_3326_; lean_object* v_cache_3327_; lean_object* v___x_3328_; 
v___x_3325_ = lean_st_ref_get(v_a_3211_);
v_canon_3326_ = lean_ctor_get(v___x_3325_, 11);
lean_inc_ref(v_canon_3326_);
lean_dec(v___x_3325_);
v_cache_3327_ = lean_ctor_get(v_canon_3326_, 0);
lean_inc_ref(v_cache_3327_);
lean_dec_ref(v_canon_3326_);
v___x_3328_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_3327_, v_e_3208_);
lean_dec_ref(v_cache_3327_);
if (lean_obj_tag(v___x_3328_) == 0)
{
lean_object* v___x_3329_; 
lean_inc_ref(v_e_3208_);
v___x_3329_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3329_) == 0)
{
lean_object* v_a_3330_; lean_object* v___x_3332_; uint8_t v_isShared_3333_; uint8_t v_isSharedCheck_3370_; 
v_a_3330_ = lean_ctor_get(v___x_3329_, 0);
v_isSharedCheck_3370_ = !lean_is_exclusive(v___x_3329_);
if (v_isSharedCheck_3370_ == 0)
{
v___x_3332_ = v___x_3329_;
v_isShared_3333_ = v_isSharedCheck_3370_;
goto v_resetjp_3331_;
}
else
{
lean_inc(v_a_3330_);
lean_dec(v___x_3329_);
v___x_3332_ = lean_box(0);
v_isShared_3333_ = v_isSharedCheck_3370_;
goto v_resetjp_3331_;
}
v_resetjp_3331_:
{
lean_object* v___x_3334_; lean_object* v_canon_3335_; lean_object* v_share_3336_; lean_object* v_maxFVar_3337_; lean_object* v_proofInstInfo_3338_; lean_object* v_proofInstInfoFVar_3339_; lean_object* v_letValue_3340_; lean_object* v_inferType_3341_; lean_object* v_getLevel_3342_; lean_object* v_congrInfo_3343_; lean_object* v_defEqI_3344_; lean_object* v_extensions_3345_; lean_object* v_issues_3346_; lean_object* v_instanceOverrides_3347_; uint8_t v_debug_3348_; lean_object* v___x_3350_; uint8_t v_isShared_3351_; uint8_t v_isSharedCheck_3369_; 
v___x_3334_ = lean_st_ref_take(v_a_3211_);
v_canon_3335_ = lean_ctor_get(v___x_3334_, 11);
v_share_3336_ = lean_ctor_get(v___x_3334_, 0);
v_maxFVar_3337_ = lean_ctor_get(v___x_3334_, 1);
v_proofInstInfo_3338_ = lean_ctor_get(v___x_3334_, 2);
v_proofInstInfoFVar_3339_ = lean_ctor_get(v___x_3334_, 3);
v_letValue_3340_ = lean_ctor_get(v___x_3334_, 4);
v_inferType_3341_ = lean_ctor_get(v___x_3334_, 5);
v_getLevel_3342_ = lean_ctor_get(v___x_3334_, 6);
v_congrInfo_3343_ = lean_ctor_get(v___x_3334_, 7);
v_defEqI_3344_ = lean_ctor_get(v___x_3334_, 8);
v_extensions_3345_ = lean_ctor_get(v___x_3334_, 9);
v_issues_3346_ = lean_ctor_get(v___x_3334_, 10);
v_instanceOverrides_3347_ = lean_ctor_get(v___x_3334_, 12);
v_debug_3348_ = lean_ctor_get_uint8(v___x_3334_, sizeof(void*)*13);
v_isSharedCheck_3369_ = !lean_is_exclusive(v___x_3334_);
if (v_isSharedCheck_3369_ == 0)
{
v___x_3350_ = v___x_3334_;
v_isShared_3351_ = v_isSharedCheck_3369_;
goto v_resetjp_3349_;
}
else
{
lean_inc(v_instanceOverrides_3347_);
lean_inc(v_canon_3335_);
lean_inc(v_issues_3346_);
lean_inc(v_extensions_3345_);
lean_inc(v_defEqI_3344_);
lean_inc(v_congrInfo_3343_);
lean_inc(v_getLevel_3342_);
lean_inc(v_inferType_3341_);
lean_inc(v_letValue_3340_);
lean_inc(v_proofInstInfoFVar_3339_);
lean_inc(v_proofInstInfo_3338_);
lean_inc(v_maxFVar_3337_);
lean_inc(v_share_3336_);
lean_dec(v___x_3334_);
v___x_3350_ = lean_box(0);
v_isShared_3351_ = v_isSharedCheck_3369_;
goto v_resetjp_3349_;
}
v_resetjp_3349_:
{
lean_object* v_cache_3352_; lean_object* v_cacheInType_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3368_; 
v_cache_3352_ = lean_ctor_get(v_canon_3335_, 0);
v_cacheInType_3353_ = lean_ctor_get(v_canon_3335_, 1);
v_isSharedCheck_3368_ = !lean_is_exclusive(v_canon_3335_);
if (v_isSharedCheck_3368_ == 0)
{
v___x_3355_ = v_canon_3335_;
v_isShared_3356_ = v_isSharedCheck_3368_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_cacheInType_3353_);
lean_inc(v_cache_3352_);
lean_dec(v_canon_3335_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3368_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3357_; lean_object* v___x_3359_; 
lean_inc(v_a_3330_);
v___x_3357_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_3352_, v_e_3208_, v_a_3330_);
if (v_isShared_3356_ == 0)
{
lean_ctor_set(v___x_3355_, 0, v___x_3357_);
v___x_3359_ = v___x_3355_;
goto v_reusejp_3358_;
}
else
{
lean_object* v_reuseFailAlloc_3367_; 
v_reuseFailAlloc_3367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3367_, 0, v___x_3357_);
lean_ctor_set(v_reuseFailAlloc_3367_, 1, v_cacheInType_3353_);
v___x_3359_ = v_reuseFailAlloc_3367_;
goto v_reusejp_3358_;
}
v_reusejp_3358_:
{
lean_object* v___x_3361_; 
if (v_isShared_3351_ == 0)
{
lean_ctor_set(v___x_3350_, 11, v___x_3359_);
v___x_3361_ = v___x_3350_;
goto v_reusejp_3360_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v_share_3336_);
lean_ctor_set(v_reuseFailAlloc_3366_, 1, v_maxFVar_3337_);
lean_ctor_set(v_reuseFailAlloc_3366_, 2, v_proofInstInfo_3338_);
lean_ctor_set(v_reuseFailAlloc_3366_, 3, v_proofInstInfoFVar_3339_);
lean_ctor_set(v_reuseFailAlloc_3366_, 4, v_letValue_3340_);
lean_ctor_set(v_reuseFailAlloc_3366_, 5, v_inferType_3341_);
lean_ctor_set(v_reuseFailAlloc_3366_, 6, v_getLevel_3342_);
lean_ctor_set(v_reuseFailAlloc_3366_, 7, v_congrInfo_3343_);
lean_ctor_set(v_reuseFailAlloc_3366_, 8, v_defEqI_3344_);
lean_ctor_set(v_reuseFailAlloc_3366_, 9, v_extensions_3345_);
lean_ctor_set(v_reuseFailAlloc_3366_, 10, v_issues_3346_);
lean_ctor_set(v_reuseFailAlloc_3366_, 11, v___x_3359_);
lean_ctor_set(v_reuseFailAlloc_3366_, 12, v_instanceOverrides_3347_);
lean_ctor_set_uint8(v_reuseFailAlloc_3366_, sizeof(void*)*13, v_debug_3348_);
v___x_3361_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3360_;
}
v_reusejp_3360_:
{
lean_object* v___x_3362_; lean_object* v___x_3364_; 
v___x_3362_ = lean_st_ref_put(v_a_3211_, v___x_3361_);
if (v_isShared_3333_ == 0)
{
v___x_3364_ = v___x_3332_;
goto v_reusejp_3363_;
}
else
{
lean_object* v_reuseFailAlloc_3365_; 
v_reuseFailAlloc_3365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3365_, 0, v_a_3330_);
v___x_3364_ = v_reuseFailAlloc_3365_;
goto v_reusejp_3363_;
}
v_reusejp_3363_:
{
return v___x_3364_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3329_;
}
}
else
{
lean_object* v_val_3371_; lean_object* v___x_3373_; uint8_t v_isShared_3374_; uint8_t v_isSharedCheck_3378_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3371_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3378_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3378_ == 0)
{
v___x_3373_ = v___x_3328_;
v_isShared_3374_ = v_isSharedCheck_3378_;
goto v_resetjp_3372_;
}
else
{
lean_inc(v_val_3371_);
lean_dec(v___x_3328_);
v___x_3373_ = lean_box(0);
v_isShared_3374_ = v_isSharedCheck_3378_;
goto v_resetjp_3372_;
}
v_resetjp_3372_:
{
lean_object* v___x_3376_; 
if (v_isShared_3374_ == 0)
{
lean_ctor_set_tag(v___x_3373_, 0);
v___x_3376_ = v___x_3373_;
goto v_reusejp_3375_;
}
else
{
lean_object* v_reuseFailAlloc_3377_; 
v_reuseFailAlloc_3377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3377_, 0, v_val_3371_);
v___x_3376_ = v_reuseFailAlloc_3377_;
goto v_reusejp_3375_;
}
v_reusejp_3375_:
{
return v___x_3376_;
}
}
}
}
else
{
lean_object* v___x_3379_; lean_object* v_canon_3380_; lean_object* v_cacheInType_3381_; lean_object* v___x_3382_; 
v___x_3379_ = lean_st_ref_get(v_a_3211_);
v_canon_3380_ = lean_ctor_get(v___x_3379_, 11);
lean_inc_ref(v_canon_3380_);
lean_dec(v___x_3379_);
v_cacheInType_3381_ = lean_ctor_get(v_canon_3380_, 1);
lean_inc_ref(v_cacheInType_3381_);
lean_dec_ref(v_canon_3380_);
v___x_3382_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_3381_, v_e_3208_);
lean_dec_ref(v_cacheInType_3381_);
if (lean_obj_tag(v___x_3382_) == 0)
{
lean_object* v___x_3383_; 
lean_inc_ref(v_e_3208_);
v___x_3383_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3383_) == 0)
{
lean_object* v_a_3384_; lean_object* v___x_3386_; uint8_t v_isShared_3387_; uint8_t v_isSharedCheck_3424_; 
v_a_3384_ = lean_ctor_get(v___x_3383_, 0);
v_isSharedCheck_3424_ = !lean_is_exclusive(v___x_3383_);
if (v_isSharedCheck_3424_ == 0)
{
v___x_3386_ = v___x_3383_;
v_isShared_3387_ = v_isSharedCheck_3424_;
goto v_resetjp_3385_;
}
else
{
lean_inc(v_a_3384_);
lean_dec(v___x_3383_);
v___x_3386_ = lean_box(0);
v_isShared_3387_ = v_isSharedCheck_3424_;
goto v_resetjp_3385_;
}
v_resetjp_3385_:
{
lean_object* v___x_3388_; lean_object* v_canon_3389_; lean_object* v_share_3390_; lean_object* v_maxFVar_3391_; lean_object* v_proofInstInfo_3392_; lean_object* v_proofInstInfoFVar_3393_; lean_object* v_letValue_3394_; lean_object* v_inferType_3395_; lean_object* v_getLevel_3396_; lean_object* v_congrInfo_3397_; lean_object* v_defEqI_3398_; lean_object* v_extensions_3399_; lean_object* v_issues_3400_; lean_object* v_instanceOverrides_3401_; uint8_t v_debug_3402_; lean_object* v___x_3404_; uint8_t v_isShared_3405_; uint8_t v_isSharedCheck_3423_; 
v___x_3388_ = lean_st_ref_take(v_a_3211_);
v_canon_3389_ = lean_ctor_get(v___x_3388_, 11);
v_share_3390_ = lean_ctor_get(v___x_3388_, 0);
v_maxFVar_3391_ = lean_ctor_get(v___x_3388_, 1);
v_proofInstInfo_3392_ = lean_ctor_get(v___x_3388_, 2);
v_proofInstInfoFVar_3393_ = lean_ctor_get(v___x_3388_, 3);
v_letValue_3394_ = lean_ctor_get(v___x_3388_, 4);
v_inferType_3395_ = lean_ctor_get(v___x_3388_, 5);
v_getLevel_3396_ = lean_ctor_get(v___x_3388_, 6);
v_congrInfo_3397_ = lean_ctor_get(v___x_3388_, 7);
v_defEqI_3398_ = lean_ctor_get(v___x_3388_, 8);
v_extensions_3399_ = lean_ctor_get(v___x_3388_, 9);
v_issues_3400_ = lean_ctor_get(v___x_3388_, 10);
v_instanceOverrides_3401_ = lean_ctor_get(v___x_3388_, 12);
v_debug_3402_ = lean_ctor_get_uint8(v___x_3388_, sizeof(void*)*13);
v_isSharedCheck_3423_ = !lean_is_exclusive(v___x_3388_);
if (v_isSharedCheck_3423_ == 0)
{
v___x_3404_ = v___x_3388_;
v_isShared_3405_ = v_isSharedCheck_3423_;
goto v_resetjp_3403_;
}
else
{
lean_inc(v_instanceOverrides_3401_);
lean_inc(v_canon_3389_);
lean_inc(v_issues_3400_);
lean_inc(v_extensions_3399_);
lean_inc(v_defEqI_3398_);
lean_inc(v_congrInfo_3397_);
lean_inc(v_getLevel_3396_);
lean_inc(v_inferType_3395_);
lean_inc(v_letValue_3394_);
lean_inc(v_proofInstInfoFVar_3393_);
lean_inc(v_proofInstInfo_3392_);
lean_inc(v_maxFVar_3391_);
lean_inc(v_share_3390_);
lean_dec(v___x_3388_);
v___x_3404_ = lean_box(0);
v_isShared_3405_ = v_isSharedCheck_3423_;
goto v_resetjp_3403_;
}
v_resetjp_3403_:
{
lean_object* v_cache_3406_; lean_object* v_cacheInType_3407_; lean_object* v___x_3409_; uint8_t v_isShared_3410_; uint8_t v_isSharedCheck_3422_; 
v_cache_3406_ = lean_ctor_get(v_canon_3389_, 0);
v_cacheInType_3407_ = lean_ctor_get(v_canon_3389_, 1);
v_isSharedCheck_3422_ = !lean_is_exclusive(v_canon_3389_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3409_ = v_canon_3389_;
v_isShared_3410_ = v_isSharedCheck_3422_;
goto v_resetjp_3408_;
}
else
{
lean_inc(v_cacheInType_3407_);
lean_inc(v_cache_3406_);
lean_dec(v_canon_3389_);
v___x_3409_ = lean_box(0);
v_isShared_3410_ = v_isSharedCheck_3422_;
goto v_resetjp_3408_;
}
v_resetjp_3408_:
{
lean_object* v___x_3411_; lean_object* v___x_3413_; 
lean_inc(v_a_3384_);
v___x_3411_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_3407_, v_e_3208_, v_a_3384_);
if (v_isShared_3410_ == 0)
{
lean_ctor_set(v___x_3409_, 1, v___x_3411_);
v___x_3413_ = v___x_3409_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3421_; 
v_reuseFailAlloc_3421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3421_, 0, v_cache_3406_);
lean_ctor_set(v_reuseFailAlloc_3421_, 1, v___x_3411_);
v___x_3413_ = v_reuseFailAlloc_3421_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
lean_object* v___x_3415_; 
if (v_isShared_3405_ == 0)
{
lean_ctor_set(v___x_3404_, 11, v___x_3413_);
v___x_3415_ = v___x_3404_;
goto v_reusejp_3414_;
}
else
{
lean_object* v_reuseFailAlloc_3420_; 
v_reuseFailAlloc_3420_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3420_, 0, v_share_3390_);
lean_ctor_set(v_reuseFailAlloc_3420_, 1, v_maxFVar_3391_);
lean_ctor_set(v_reuseFailAlloc_3420_, 2, v_proofInstInfo_3392_);
lean_ctor_set(v_reuseFailAlloc_3420_, 3, v_proofInstInfoFVar_3393_);
lean_ctor_set(v_reuseFailAlloc_3420_, 4, v_letValue_3394_);
lean_ctor_set(v_reuseFailAlloc_3420_, 5, v_inferType_3395_);
lean_ctor_set(v_reuseFailAlloc_3420_, 6, v_getLevel_3396_);
lean_ctor_set(v_reuseFailAlloc_3420_, 7, v_congrInfo_3397_);
lean_ctor_set(v_reuseFailAlloc_3420_, 8, v_defEqI_3398_);
lean_ctor_set(v_reuseFailAlloc_3420_, 9, v_extensions_3399_);
lean_ctor_set(v_reuseFailAlloc_3420_, 10, v_issues_3400_);
lean_ctor_set(v_reuseFailAlloc_3420_, 11, v___x_3413_);
lean_ctor_set(v_reuseFailAlloc_3420_, 12, v_instanceOverrides_3401_);
lean_ctor_set_uint8(v_reuseFailAlloc_3420_, sizeof(void*)*13, v_debug_3402_);
v___x_3415_ = v_reuseFailAlloc_3420_;
goto v_reusejp_3414_;
}
v_reusejp_3414_:
{
lean_object* v___x_3416_; lean_object* v___x_3418_; 
v___x_3416_ = lean_st_ref_put(v_a_3211_, v___x_3415_);
if (v_isShared_3387_ == 0)
{
v___x_3418_ = v___x_3386_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_a_3384_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3383_;
}
}
else
{
lean_object* v_val_3425_; lean_object* v___x_3427_; uint8_t v_isShared_3428_; uint8_t v_isSharedCheck_3432_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3425_ = lean_ctor_get(v___x_3382_, 0);
v_isSharedCheck_3432_ = !lean_is_exclusive(v___x_3382_);
if (v_isSharedCheck_3432_ == 0)
{
v___x_3427_ = v___x_3382_;
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
else
{
lean_inc(v_val_3425_);
lean_dec(v___x_3382_);
v___x_3427_ = lean_box(0);
v_isShared_3428_ = v_isSharedCheck_3432_;
goto v_resetjp_3426_;
}
v_resetjp_3426_:
{
lean_object* v___x_3430_; 
if (v_isShared_3428_ == 0)
{
lean_ctor_set_tag(v___x_3427_, 0);
v___x_3430_ = v___x_3427_;
goto v_reusejp_3429_;
}
else
{
lean_object* v_reuseFailAlloc_3431_; 
v_reuseFailAlloc_3431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3431_, 0, v_val_3425_);
v___x_3430_ = v_reuseFailAlloc_3431_;
goto v_reusejp_3429_;
}
v_reusejp_3429_:
{
return v___x_3430_;
}
}
}
}
}
case 7:
{
lean_object* v___x_3433_; 
v___x_3433_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0));
if (v_a_3209_ == 0)
{
lean_object* v___x_3434_; lean_object* v_canon_3435_; lean_object* v_cache_3436_; lean_object* v___x_3437_; 
v___x_3434_ = lean_st_ref_get(v_a_3211_);
v_canon_3435_ = lean_ctor_get(v___x_3434_, 11);
lean_inc_ref(v_canon_3435_);
lean_dec(v___x_3434_);
v_cache_3436_ = lean_ctor_get(v_canon_3435_, 0);
lean_inc_ref(v_cache_3436_);
lean_dec_ref(v_canon_3435_);
v___x_3437_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_3436_, v_e_3208_);
lean_dec_ref(v_cache_3436_);
if (lean_obj_tag(v___x_3437_) == 0)
{
lean_object* v___x_3438_; 
lean_inc_ref(v_e_3208_);
v___x_3438_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_3433_, v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3438_) == 0)
{
lean_object* v_a_3439_; lean_object* v___x_3441_; uint8_t v_isShared_3442_; uint8_t v_isSharedCheck_3479_; 
v_a_3439_ = lean_ctor_get(v___x_3438_, 0);
v_isSharedCheck_3479_ = !lean_is_exclusive(v___x_3438_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3441_ = v___x_3438_;
v_isShared_3442_ = v_isSharedCheck_3479_;
goto v_resetjp_3440_;
}
else
{
lean_inc(v_a_3439_);
lean_dec(v___x_3438_);
v___x_3441_ = lean_box(0);
v_isShared_3442_ = v_isSharedCheck_3479_;
goto v_resetjp_3440_;
}
v_resetjp_3440_:
{
lean_object* v___x_3443_; lean_object* v_canon_3444_; lean_object* v_share_3445_; lean_object* v_maxFVar_3446_; lean_object* v_proofInstInfo_3447_; lean_object* v_proofInstInfoFVar_3448_; lean_object* v_letValue_3449_; lean_object* v_inferType_3450_; lean_object* v_getLevel_3451_; lean_object* v_congrInfo_3452_; lean_object* v_defEqI_3453_; lean_object* v_extensions_3454_; lean_object* v_issues_3455_; lean_object* v_instanceOverrides_3456_; uint8_t v_debug_3457_; lean_object* v___x_3459_; uint8_t v_isShared_3460_; uint8_t v_isSharedCheck_3478_; 
v___x_3443_ = lean_st_ref_take(v_a_3211_);
v_canon_3444_ = lean_ctor_get(v___x_3443_, 11);
v_share_3445_ = lean_ctor_get(v___x_3443_, 0);
v_maxFVar_3446_ = lean_ctor_get(v___x_3443_, 1);
v_proofInstInfo_3447_ = lean_ctor_get(v___x_3443_, 2);
v_proofInstInfoFVar_3448_ = lean_ctor_get(v___x_3443_, 3);
v_letValue_3449_ = lean_ctor_get(v___x_3443_, 4);
v_inferType_3450_ = lean_ctor_get(v___x_3443_, 5);
v_getLevel_3451_ = lean_ctor_get(v___x_3443_, 6);
v_congrInfo_3452_ = lean_ctor_get(v___x_3443_, 7);
v_defEqI_3453_ = lean_ctor_get(v___x_3443_, 8);
v_extensions_3454_ = lean_ctor_get(v___x_3443_, 9);
v_issues_3455_ = lean_ctor_get(v___x_3443_, 10);
v_instanceOverrides_3456_ = lean_ctor_get(v___x_3443_, 12);
v_debug_3457_ = lean_ctor_get_uint8(v___x_3443_, sizeof(void*)*13);
v_isSharedCheck_3478_ = !lean_is_exclusive(v___x_3443_);
if (v_isSharedCheck_3478_ == 0)
{
v___x_3459_ = v___x_3443_;
v_isShared_3460_ = v_isSharedCheck_3478_;
goto v_resetjp_3458_;
}
else
{
lean_inc(v_instanceOverrides_3456_);
lean_inc(v_canon_3444_);
lean_inc(v_issues_3455_);
lean_inc(v_extensions_3454_);
lean_inc(v_defEqI_3453_);
lean_inc(v_congrInfo_3452_);
lean_inc(v_getLevel_3451_);
lean_inc(v_inferType_3450_);
lean_inc(v_letValue_3449_);
lean_inc(v_proofInstInfoFVar_3448_);
lean_inc(v_proofInstInfo_3447_);
lean_inc(v_maxFVar_3446_);
lean_inc(v_share_3445_);
lean_dec(v___x_3443_);
v___x_3459_ = lean_box(0);
v_isShared_3460_ = v_isSharedCheck_3478_;
goto v_resetjp_3458_;
}
v_resetjp_3458_:
{
lean_object* v_cache_3461_; lean_object* v_cacheInType_3462_; lean_object* v___x_3464_; uint8_t v_isShared_3465_; uint8_t v_isSharedCheck_3477_; 
v_cache_3461_ = lean_ctor_get(v_canon_3444_, 0);
v_cacheInType_3462_ = lean_ctor_get(v_canon_3444_, 1);
v_isSharedCheck_3477_ = !lean_is_exclusive(v_canon_3444_);
if (v_isSharedCheck_3477_ == 0)
{
v___x_3464_ = v_canon_3444_;
v_isShared_3465_ = v_isSharedCheck_3477_;
goto v_resetjp_3463_;
}
else
{
lean_inc(v_cacheInType_3462_);
lean_inc(v_cache_3461_);
lean_dec(v_canon_3444_);
v___x_3464_ = lean_box(0);
v_isShared_3465_ = v_isSharedCheck_3477_;
goto v_resetjp_3463_;
}
v_resetjp_3463_:
{
lean_object* v___x_3466_; lean_object* v___x_3468_; 
lean_inc(v_a_3439_);
v___x_3466_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_3461_, v_e_3208_, v_a_3439_);
if (v_isShared_3465_ == 0)
{
lean_ctor_set(v___x_3464_, 0, v___x_3466_);
v___x_3468_ = v___x_3464_;
goto v_reusejp_3467_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v___x_3466_);
lean_ctor_set(v_reuseFailAlloc_3476_, 1, v_cacheInType_3462_);
v___x_3468_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3467_;
}
v_reusejp_3467_:
{
lean_object* v___x_3470_; 
if (v_isShared_3460_ == 0)
{
lean_ctor_set(v___x_3459_, 11, v___x_3468_);
v___x_3470_ = v___x_3459_;
goto v_reusejp_3469_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v_share_3445_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v_maxFVar_3446_);
lean_ctor_set(v_reuseFailAlloc_3475_, 2, v_proofInstInfo_3447_);
lean_ctor_set(v_reuseFailAlloc_3475_, 3, v_proofInstInfoFVar_3448_);
lean_ctor_set(v_reuseFailAlloc_3475_, 4, v_letValue_3449_);
lean_ctor_set(v_reuseFailAlloc_3475_, 5, v_inferType_3450_);
lean_ctor_set(v_reuseFailAlloc_3475_, 6, v_getLevel_3451_);
lean_ctor_set(v_reuseFailAlloc_3475_, 7, v_congrInfo_3452_);
lean_ctor_set(v_reuseFailAlloc_3475_, 8, v_defEqI_3453_);
lean_ctor_set(v_reuseFailAlloc_3475_, 9, v_extensions_3454_);
lean_ctor_set(v_reuseFailAlloc_3475_, 10, v_issues_3455_);
lean_ctor_set(v_reuseFailAlloc_3475_, 11, v___x_3468_);
lean_ctor_set(v_reuseFailAlloc_3475_, 12, v_instanceOverrides_3456_);
lean_ctor_set_uint8(v_reuseFailAlloc_3475_, sizeof(void*)*13, v_debug_3457_);
v___x_3470_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3469_;
}
v_reusejp_3469_:
{
lean_object* v___x_3471_; lean_object* v___x_3473_; 
v___x_3471_ = lean_st_ref_put(v_a_3211_, v___x_3470_);
if (v_isShared_3442_ == 0)
{
v___x_3473_ = v___x_3441_;
goto v_reusejp_3472_;
}
else
{
lean_object* v_reuseFailAlloc_3474_; 
v_reuseFailAlloc_3474_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3474_, 0, v_a_3439_);
v___x_3473_ = v_reuseFailAlloc_3474_;
goto v_reusejp_3472_;
}
v_reusejp_3472_:
{
return v___x_3473_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3438_;
}
}
else
{
lean_object* v_val_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3487_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3480_ = lean_ctor_get(v___x_3437_, 0);
v_isSharedCheck_3487_ = !lean_is_exclusive(v___x_3437_);
if (v_isSharedCheck_3487_ == 0)
{
v___x_3482_ = v___x_3437_;
v_isShared_3483_ = v_isSharedCheck_3487_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_val_3480_);
lean_dec(v___x_3437_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3487_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
lean_object* v___x_3485_; 
if (v_isShared_3483_ == 0)
{
lean_ctor_set_tag(v___x_3482_, 0);
v___x_3485_ = v___x_3482_;
goto v_reusejp_3484_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v_val_3480_);
v___x_3485_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3484_;
}
v_reusejp_3484_:
{
return v___x_3485_;
}
}
}
}
else
{
lean_object* v___x_3488_; lean_object* v_canon_3489_; lean_object* v_cacheInType_3490_; lean_object* v___x_3491_; 
v___x_3488_ = lean_st_ref_get(v_a_3211_);
v_canon_3489_ = lean_ctor_get(v___x_3488_, 11);
lean_inc_ref(v_canon_3489_);
lean_dec(v___x_3488_);
v_cacheInType_3490_ = lean_ctor_get(v_canon_3489_, 1);
lean_inc_ref(v_cacheInType_3490_);
lean_dec_ref(v_canon_3489_);
v___x_3491_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_3490_, v_e_3208_);
lean_dec_ref(v_cacheInType_3490_);
if (lean_obj_tag(v___x_3491_) == 0)
{
lean_object* v___x_3492_; 
lean_inc_ref(v_e_3208_);
v___x_3492_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_3433_, v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3492_) == 0)
{
lean_object* v_a_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3533_; 
v_a_3493_ = lean_ctor_get(v___x_3492_, 0);
v_isSharedCheck_3533_ = !lean_is_exclusive(v___x_3492_);
if (v_isSharedCheck_3533_ == 0)
{
v___x_3495_ = v___x_3492_;
v_isShared_3496_ = v_isSharedCheck_3533_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_a_3493_);
lean_dec(v___x_3492_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3533_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v___x_3497_; lean_object* v_canon_3498_; lean_object* v_share_3499_; lean_object* v_maxFVar_3500_; lean_object* v_proofInstInfo_3501_; lean_object* v_proofInstInfoFVar_3502_; lean_object* v_letValue_3503_; lean_object* v_inferType_3504_; lean_object* v_getLevel_3505_; lean_object* v_congrInfo_3506_; lean_object* v_defEqI_3507_; lean_object* v_extensions_3508_; lean_object* v_issues_3509_; lean_object* v_instanceOverrides_3510_; uint8_t v_debug_3511_; lean_object* v___x_3513_; uint8_t v_isShared_3514_; uint8_t v_isSharedCheck_3532_; 
v___x_3497_ = lean_st_ref_take(v_a_3211_);
v_canon_3498_ = lean_ctor_get(v___x_3497_, 11);
v_share_3499_ = lean_ctor_get(v___x_3497_, 0);
v_maxFVar_3500_ = lean_ctor_get(v___x_3497_, 1);
v_proofInstInfo_3501_ = lean_ctor_get(v___x_3497_, 2);
v_proofInstInfoFVar_3502_ = lean_ctor_get(v___x_3497_, 3);
v_letValue_3503_ = lean_ctor_get(v___x_3497_, 4);
v_inferType_3504_ = lean_ctor_get(v___x_3497_, 5);
v_getLevel_3505_ = lean_ctor_get(v___x_3497_, 6);
v_congrInfo_3506_ = lean_ctor_get(v___x_3497_, 7);
v_defEqI_3507_ = lean_ctor_get(v___x_3497_, 8);
v_extensions_3508_ = lean_ctor_get(v___x_3497_, 9);
v_issues_3509_ = lean_ctor_get(v___x_3497_, 10);
v_instanceOverrides_3510_ = lean_ctor_get(v___x_3497_, 12);
v_debug_3511_ = lean_ctor_get_uint8(v___x_3497_, sizeof(void*)*13);
v_isSharedCheck_3532_ = !lean_is_exclusive(v___x_3497_);
if (v_isSharedCheck_3532_ == 0)
{
v___x_3513_ = v___x_3497_;
v_isShared_3514_ = v_isSharedCheck_3532_;
goto v_resetjp_3512_;
}
else
{
lean_inc(v_instanceOverrides_3510_);
lean_inc(v_canon_3498_);
lean_inc(v_issues_3509_);
lean_inc(v_extensions_3508_);
lean_inc(v_defEqI_3507_);
lean_inc(v_congrInfo_3506_);
lean_inc(v_getLevel_3505_);
lean_inc(v_inferType_3504_);
lean_inc(v_letValue_3503_);
lean_inc(v_proofInstInfoFVar_3502_);
lean_inc(v_proofInstInfo_3501_);
lean_inc(v_maxFVar_3500_);
lean_inc(v_share_3499_);
lean_dec(v___x_3497_);
v___x_3513_ = lean_box(0);
v_isShared_3514_ = v_isSharedCheck_3532_;
goto v_resetjp_3512_;
}
v_resetjp_3512_:
{
lean_object* v_cache_3515_; lean_object* v_cacheInType_3516_; lean_object* v___x_3518_; uint8_t v_isShared_3519_; uint8_t v_isSharedCheck_3531_; 
v_cache_3515_ = lean_ctor_get(v_canon_3498_, 0);
v_cacheInType_3516_ = lean_ctor_get(v_canon_3498_, 1);
v_isSharedCheck_3531_ = !lean_is_exclusive(v_canon_3498_);
if (v_isSharedCheck_3531_ == 0)
{
v___x_3518_ = v_canon_3498_;
v_isShared_3519_ = v_isSharedCheck_3531_;
goto v_resetjp_3517_;
}
else
{
lean_inc(v_cacheInType_3516_);
lean_inc(v_cache_3515_);
lean_dec(v_canon_3498_);
v___x_3518_ = lean_box(0);
v_isShared_3519_ = v_isSharedCheck_3531_;
goto v_resetjp_3517_;
}
v_resetjp_3517_:
{
lean_object* v___x_3520_; lean_object* v___x_3522_; 
lean_inc(v_a_3493_);
v___x_3520_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_3516_, v_e_3208_, v_a_3493_);
if (v_isShared_3519_ == 0)
{
lean_ctor_set(v___x_3518_, 1, v___x_3520_);
v___x_3522_ = v___x_3518_;
goto v_reusejp_3521_;
}
else
{
lean_object* v_reuseFailAlloc_3530_; 
v_reuseFailAlloc_3530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3530_, 0, v_cache_3515_);
lean_ctor_set(v_reuseFailAlloc_3530_, 1, v___x_3520_);
v___x_3522_ = v_reuseFailAlloc_3530_;
goto v_reusejp_3521_;
}
v_reusejp_3521_:
{
lean_object* v___x_3524_; 
if (v_isShared_3514_ == 0)
{
lean_ctor_set(v___x_3513_, 11, v___x_3522_);
v___x_3524_ = v___x_3513_;
goto v_reusejp_3523_;
}
else
{
lean_object* v_reuseFailAlloc_3529_; 
v_reuseFailAlloc_3529_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3529_, 0, v_share_3499_);
lean_ctor_set(v_reuseFailAlloc_3529_, 1, v_maxFVar_3500_);
lean_ctor_set(v_reuseFailAlloc_3529_, 2, v_proofInstInfo_3501_);
lean_ctor_set(v_reuseFailAlloc_3529_, 3, v_proofInstInfoFVar_3502_);
lean_ctor_set(v_reuseFailAlloc_3529_, 4, v_letValue_3503_);
lean_ctor_set(v_reuseFailAlloc_3529_, 5, v_inferType_3504_);
lean_ctor_set(v_reuseFailAlloc_3529_, 6, v_getLevel_3505_);
lean_ctor_set(v_reuseFailAlloc_3529_, 7, v_congrInfo_3506_);
lean_ctor_set(v_reuseFailAlloc_3529_, 8, v_defEqI_3507_);
lean_ctor_set(v_reuseFailAlloc_3529_, 9, v_extensions_3508_);
lean_ctor_set(v_reuseFailAlloc_3529_, 10, v_issues_3509_);
lean_ctor_set(v_reuseFailAlloc_3529_, 11, v___x_3522_);
lean_ctor_set(v_reuseFailAlloc_3529_, 12, v_instanceOverrides_3510_);
lean_ctor_set_uint8(v_reuseFailAlloc_3529_, sizeof(void*)*13, v_debug_3511_);
v___x_3524_ = v_reuseFailAlloc_3529_;
goto v_reusejp_3523_;
}
v_reusejp_3523_:
{
lean_object* v___x_3525_; lean_object* v___x_3527_; 
v___x_3525_ = lean_st_ref_put(v_a_3211_, v___x_3524_);
if (v_isShared_3496_ == 0)
{
v___x_3527_ = v___x_3495_;
goto v_reusejp_3526_;
}
else
{
lean_object* v_reuseFailAlloc_3528_; 
v_reuseFailAlloc_3528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3528_, 0, v_a_3493_);
v___x_3527_ = v_reuseFailAlloc_3528_;
goto v_reusejp_3526_;
}
v_reusejp_3526_:
{
return v___x_3527_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3492_;
}
}
else
{
lean_object* v_val_3534_; lean_object* v___x_3536_; uint8_t v_isShared_3537_; uint8_t v_isSharedCheck_3541_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3534_ = lean_ctor_get(v___x_3491_, 0);
v_isSharedCheck_3541_ = !lean_is_exclusive(v___x_3491_);
if (v_isSharedCheck_3541_ == 0)
{
v___x_3536_ = v___x_3491_;
v_isShared_3537_ = v_isSharedCheck_3541_;
goto v_resetjp_3535_;
}
else
{
lean_inc(v_val_3534_);
lean_dec(v___x_3491_);
v___x_3536_ = lean_box(0);
v_isShared_3537_ = v_isSharedCheck_3541_;
goto v_resetjp_3535_;
}
v_resetjp_3535_:
{
lean_object* v___x_3539_; 
if (v_isShared_3537_ == 0)
{
lean_ctor_set_tag(v___x_3536_, 0);
v___x_3539_ = v___x_3536_;
goto v_reusejp_3538_;
}
else
{
lean_object* v_reuseFailAlloc_3540_; 
v_reuseFailAlloc_3540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3540_, 0, v_val_3534_);
v___x_3539_ = v_reuseFailAlloc_3540_;
goto v_reusejp_3538_;
}
v_reusejp_3538_:
{
return v___x_3539_;
}
}
}
}
}
case 8:
{
lean_object* v___x_3542_; 
v___x_3542_ = ((lean_object*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___closed__0));
if (v_a_3209_ == 0)
{
lean_object* v___x_3543_; lean_object* v_canon_3544_; lean_object* v_cache_3545_; lean_object* v___x_3546_; 
v___x_3543_ = lean_st_ref_get(v_a_3211_);
v_canon_3544_ = lean_ctor_get(v___x_3543_, 11);
lean_inc_ref(v_canon_3544_);
lean_dec(v___x_3543_);
v_cache_3545_ = lean_ctor_get(v_canon_3544_, 0);
lean_inc_ref(v_cache_3545_);
lean_dec_ref(v_canon_3544_);
v___x_3546_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_3545_, v_e_3208_);
lean_dec_ref(v_cache_3545_);
if (lean_obj_tag(v___x_3546_) == 0)
{
lean_object* v___x_3547_; 
lean_inc_ref(v_e_3208_);
v___x_3547_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_3542_, v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3547_) == 0)
{
lean_object* v_a_3548_; lean_object* v___x_3550_; uint8_t v_isShared_3551_; uint8_t v_isSharedCheck_3588_; 
v_a_3548_ = lean_ctor_get(v___x_3547_, 0);
v_isSharedCheck_3588_ = !lean_is_exclusive(v___x_3547_);
if (v_isSharedCheck_3588_ == 0)
{
v___x_3550_ = v___x_3547_;
v_isShared_3551_ = v_isSharedCheck_3588_;
goto v_resetjp_3549_;
}
else
{
lean_inc(v_a_3548_);
lean_dec(v___x_3547_);
v___x_3550_ = lean_box(0);
v_isShared_3551_ = v_isSharedCheck_3588_;
goto v_resetjp_3549_;
}
v_resetjp_3549_:
{
lean_object* v___x_3552_; lean_object* v_canon_3553_; lean_object* v_share_3554_; lean_object* v_maxFVar_3555_; lean_object* v_proofInstInfo_3556_; lean_object* v_proofInstInfoFVar_3557_; lean_object* v_letValue_3558_; lean_object* v_inferType_3559_; lean_object* v_getLevel_3560_; lean_object* v_congrInfo_3561_; lean_object* v_defEqI_3562_; lean_object* v_extensions_3563_; lean_object* v_issues_3564_; lean_object* v_instanceOverrides_3565_; uint8_t v_debug_3566_; lean_object* v___x_3568_; uint8_t v_isShared_3569_; uint8_t v_isSharedCheck_3587_; 
v___x_3552_ = lean_st_ref_take(v_a_3211_);
v_canon_3553_ = lean_ctor_get(v___x_3552_, 11);
v_share_3554_ = lean_ctor_get(v___x_3552_, 0);
v_maxFVar_3555_ = lean_ctor_get(v___x_3552_, 1);
v_proofInstInfo_3556_ = lean_ctor_get(v___x_3552_, 2);
v_proofInstInfoFVar_3557_ = lean_ctor_get(v___x_3552_, 3);
v_letValue_3558_ = lean_ctor_get(v___x_3552_, 4);
v_inferType_3559_ = lean_ctor_get(v___x_3552_, 5);
v_getLevel_3560_ = lean_ctor_get(v___x_3552_, 6);
v_congrInfo_3561_ = lean_ctor_get(v___x_3552_, 7);
v_defEqI_3562_ = lean_ctor_get(v___x_3552_, 8);
v_extensions_3563_ = lean_ctor_get(v___x_3552_, 9);
v_issues_3564_ = lean_ctor_get(v___x_3552_, 10);
v_instanceOverrides_3565_ = lean_ctor_get(v___x_3552_, 12);
v_debug_3566_ = lean_ctor_get_uint8(v___x_3552_, sizeof(void*)*13);
v_isSharedCheck_3587_ = !lean_is_exclusive(v___x_3552_);
if (v_isSharedCheck_3587_ == 0)
{
v___x_3568_ = v___x_3552_;
v_isShared_3569_ = v_isSharedCheck_3587_;
goto v_resetjp_3567_;
}
else
{
lean_inc(v_instanceOverrides_3565_);
lean_inc(v_canon_3553_);
lean_inc(v_issues_3564_);
lean_inc(v_extensions_3563_);
lean_inc(v_defEqI_3562_);
lean_inc(v_congrInfo_3561_);
lean_inc(v_getLevel_3560_);
lean_inc(v_inferType_3559_);
lean_inc(v_letValue_3558_);
lean_inc(v_proofInstInfoFVar_3557_);
lean_inc(v_proofInstInfo_3556_);
lean_inc(v_maxFVar_3555_);
lean_inc(v_share_3554_);
lean_dec(v___x_3552_);
v___x_3568_ = lean_box(0);
v_isShared_3569_ = v_isSharedCheck_3587_;
goto v_resetjp_3567_;
}
v_resetjp_3567_:
{
lean_object* v_cache_3570_; lean_object* v_cacheInType_3571_; lean_object* v___x_3573_; uint8_t v_isShared_3574_; uint8_t v_isSharedCheck_3586_; 
v_cache_3570_ = lean_ctor_get(v_canon_3553_, 0);
v_cacheInType_3571_ = lean_ctor_get(v_canon_3553_, 1);
v_isSharedCheck_3586_ = !lean_is_exclusive(v_canon_3553_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3573_ = v_canon_3553_;
v_isShared_3574_ = v_isSharedCheck_3586_;
goto v_resetjp_3572_;
}
else
{
lean_inc(v_cacheInType_3571_);
lean_inc(v_cache_3570_);
lean_dec(v_canon_3553_);
v___x_3573_ = lean_box(0);
v_isShared_3574_ = v_isSharedCheck_3586_;
goto v_resetjp_3572_;
}
v_resetjp_3572_:
{
lean_object* v___x_3575_; lean_object* v___x_3577_; 
lean_inc(v_a_3548_);
v___x_3575_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_3570_, v_e_3208_, v_a_3548_);
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 0, v___x_3575_);
v___x_3577_ = v___x_3573_;
goto v_reusejp_3576_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v___x_3575_);
lean_ctor_set(v_reuseFailAlloc_3585_, 1, v_cacheInType_3571_);
v___x_3577_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3576_;
}
v_reusejp_3576_:
{
lean_object* v___x_3579_; 
if (v_isShared_3569_ == 0)
{
lean_ctor_set(v___x_3568_, 11, v___x_3577_);
v___x_3579_ = v___x_3568_;
goto v_reusejp_3578_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v_share_3554_);
lean_ctor_set(v_reuseFailAlloc_3584_, 1, v_maxFVar_3555_);
lean_ctor_set(v_reuseFailAlloc_3584_, 2, v_proofInstInfo_3556_);
lean_ctor_set(v_reuseFailAlloc_3584_, 3, v_proofInstInfoFVar_3557_);
lean_ctor_set(v_reuseFailAlloc_3584_, 4, v_letValue_3558_);
lean_ctor_set(v_reuseFailAlloc_3584_, 5, v_inferType_3559_);
lean_ctor_set(v_reuseFailAlloc_3584_, 6, v_getLevel_3560_);
lean_ctor_set(v_reuseFailAlloc_3584_, 7, v_congrInfo_3561_);
lean_ctor_set(v_reuseFailAlloc_3584_, 8, v_defEqI_3562_);
lean_ctor_set(v_reuseFailAlloc_3584_, 9, v_extensions_3563_);
lean_ctor_set(v_reuseFailAlloc_3584_, 10, v_issues_3564_);
lean_ctor_set(v_reuseFailAlloc_3584_, 11, v___x_3577_);
lean_ctor_set(v_reuseFailAlloc_3584_, 12, v_instanceOverrides_3565_);
lean_ctor_set_uint8(v_reuseFailAlloc_3584_, sizeof(void*)*13, v_debug_3566_);
v___x_3579_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3578_;
}
v_reusejp_3578_:
{
lean_object* v___x_3580_; lean_object* v___x_3582_; 
v___x_3580_ = lean_st_ref_put(v_a_3211_, v___x_3579_);
if (v_isShared_3551_ == 0)
{
v___x_3582_ = v___x_3550_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3583_; 
v_reuseFailAlloc_3583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3583_, 0, v_a_3548_);
v___x_3582_ = v_reuseFailAlloc_3583_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
return v___x_3582_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 4);
return v___x_3547_;
}
}
else
{
lean_object* v_val_3589_; lean_object* v___x_3591_; uint8_t v_isShared_3592_; uint8_t v_isSharedCheck_3596_; 
lean_dec_ref_known(v_e_3208_, 4);
v_val_3589_ = lean_ctor_get(v___x_3546_, 0);
v_isSharedCheck_3596_ = !lean_is_exclusive(v___x_3546_);
if (v_isSharedCheck_3596_ == 0)
{
v___x_3591_ = v___x_3546_;
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
else
{
lean_inc(v_val_3589_);
lean_dec(v___x_3546_);
v___x_3591_ = lean_box(0);
v_isShared_3592_ = v_isSharedCheck_3596_;
goto v_resetjp_3590_;
}
v_resetjp_3590_:
{
lean_object* v___x_3594_; 
if (v_isShared_3592_ == 0)
{
lean_ctor_set_tag(v___x_3591_, 0);
v___x_3594_ = v___x_3591_;
goto v_reusejp_3593_;
}
else
{
lean_object* v_reuseFailAlloc_3595_; 
v_reuseFailAlloc_3595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3595_, 0, v_val_3589_);
v___x_3594_ = v_reuseFailAlloc_3595_;
goto v_reusejp_3593_;
}
v_reusejp_3593_:
{
return v___x_3594_;
}
}
}
}
else
{
lean_object* v___x_3597_; lean_object* v_canon_3598_; lean_object* v_cacheInType_3599_; lean_object* v___x_3600_; 
v___x_3597_ = lean_st_ref_get(v_a_3211_);
v_canon_3598_ = lean_ctor_get(v___x_3597_, 11);
lean_inc_ref(v_canon_3598_);
lean_dec(v___x_3597_);
v_cacheInType_3599_ = lean_ctor_get(v_canon_3598_, 1);
lean_inc_ref(v_cacheInType_3599_);
lean_dec_ref(v_canon_3598_);
v___x_3600_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_3599_, v_e_3208_);
lean_dec_ref(v_cacheInType_3599_);
if (lean_obj_tag(v___x_3600_) == 0)
{
lean_object* v___x_3601_; 
lean_inc_ref(v_e_3208_);
v___x_3601_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v___x_3542_, v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3601_) == 0)
{
lean_object* v_a_3602_; lean_object* v___x_3604_; uint8_t v_isShared_3605_; uint8_t v_isSharedCheck_3642_; 
v_a_3602_ = lean_ctor_get(v___x_3601_, 0);
v_isSharedCheck_3642_ = !lean_is_exclusive(v___x_3601_);
if (v_isSharedCheck_3642_ == 0)
{
v___x_3604_ = v___x_3601_;
v_isShared_3605_ = v_isSharedCheck_3642_;
goto v_resetjp_3603_;
}
else
{
lean_inc(v_a_3602_);
lean_dec(v___x_3601_);
v___x_3604_ = lean_box(0);
v_isShared_3605_ = v_isSharedCheck_3642_;
goto v_resetjp_3603_;
}
v_resetjp_3603_:
{
lean_object* v___x_3606_; lean_object* v_canon_3607_; lean_object* v_share_3608_; lean_object* v_maxFVar_3609_; lean_object* v_proofInstInfo_3610_; lean_object* v_proofInstInfoFVar_3611_; lean_object* v_letValue_3612_; lean_object* v_inferType_3613_; lean_object* v_getLevel_3614_; lean_object* v_congrInfo_3615_; lean_object* v_defEqI_3616_; lean_object* v_extensions_3617_; lean_object* v_issues_3618_; lean_object* v_instanceOverrides_3619_; uint8_t v_debug_3620_; lean_object* v___x_3622_; uint8_t v_isShared_3623_; uint8_t v_isSharedCheck_3641_; 
v___x_3606_ = lean_st_ref_take(v_a_3211_);
v_canon_3607_ = lean_ctor_get(v___x_3606_, 11);
v_share_3608_ = lean_ctor_get(v___x_3606_, 0);
v_maxFVar_3609_ = lean_ctor_get(v___x_3606_, 1);
v_proofInstInfo_3610_ = lean_ctor_get(v___x_3606_, 2);
v_proofInstInfoFVar_3611_ = lean_ctor_get(v___x_3606_, 3);
v_letValue_3612_ = lean_ctor_get(v___x_3606_, 4);
v_inferType_3613_ = lean_ctor_get(v___x_3606_, 5);
v_getLevel_3614_ = lean_ctor_get(v___x_3606_, 6);
v_congrInfo_3615_ = lean_ctor_get(v___x_3606_, 7);
v_defEqI_3616_ = lean_ctor_get(v___x_3606_, 8);
v_extensions_3617_ = lean_ctor_get(v___x_3606_, 9);
v_issues_3618_ = lean_ctor_get(v___x_3606_, 10);
v_instanceOverrides_3619_ = lean_ctor_get(v___x_3606_, 12);
v_debug_3620_ = lean_ctor_get_uint8(v___x_3606_, sizeof(void*)*13);
v_isSharedCheck_3641_ = !lean_is_exclusive(v___x_3606_);
if (v_isSharedCheck_3641_ == 0)
{
v___x_3622_ = v___x_3606_;
v_isShared_3623_ = v_isSharedCheck_3641_;
goto v_resetjp_3621_;
}
else
{
lean_inc(v_instanceOverrides_3619_);
lean_inc(v_canon_3607_);
lean_inc(v_issues_3618_);
lean_inc(v_extensions_3617_);
lean_inc(v_defEqI_3616_);
lean_inc(v_congrInfo_3615_);
lean_inc(v_getLevel_3614_);
lean_inc(v_inferType_3613_);
lean_inc(v_letValue_3612_);
lean_inc(v_proofInstInfoFVar_3611_);
lean_inc(v_proofInstInfo_3610_);
lean_inc(v_maxFVar_3609_);
lean_inc(v_share_3608_);
lean_dec(v___x_3606_);
v___x_3622_ = lean_box(0);
v_isShared_3623_ = v_isSharedCheck_3641_;
goto v_resetjp_3621_;
}
v_resetjp_3621_:
{
lean_object* v_cache_3624_; lean_object* v_cacheInType_3625_; lean_object* v___x_3627_; uint8_t v_isShared_3628_; uint8_t v_isSharedCheck_3640_; 
v_cache_3624_ = lean_ctor_get(v_canon_3607_, 0);
v_cacheInType_3625_ = lean_ctor_get(v_canon_3607_, 1);
v_isSharedCheck_3640_ = !lean_is_exclusive(v_canon_3607_);
if (v_isSharedCheck_3640_ == 0)
{
v___x_3627_ = v_canon_3607_;
v_isShared_3628_ = v_isSharedCheck_3640_;
goto v_resetjp_3626_;
}
else
{
lean_inc(v_cacheInType_3625_);
lean_inc(v_cache_3624_);
lean_dec(v_canon_3607_);
v___x_3627_ = lean_box(0);
v_isShared_3628_ = v_isSharedCheck_3640_;
goto v_resetjp_3626_;
}
v_resetjp_3626_:
{
lean_object* v___x_3629_; lean_object* v___x_3631_; 
lean_inc(v_a_3602_);
v___x_3629_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_3625_, v_e_3208_, v_a_3602_);
if (v_isShared_3628_ == 0)
{
lean_ctor_set(v___x_3627_, 1, v___x_3629_);
v___x_3631_ = v___x_3627_;
goto v_reusejp_3630_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v_cache_3624_);
lean_ctor_set(v_reuseFailAlloc_3639_, 1, v___x_3629_);
v___x_3631_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3630_;
}
v_reusejp_3630_:
{
lean_object* v___x_3633_; 
if (v_isShared_3623_ == 0)
{
lean_ctor_set(v___x_3622_, 11, v___x_3631_);
v___x_3633_ = v___x_3622_;
goto v_reusejp_3632_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_share_3608_);
lean_ctor_set(v_reuseFailAlloc_3638_, 1, v_maxFVar_3609_);
lean_ctor_set(v_reuseFailAlloc_3638_, 2, v_proofInstInfo_3610_);
lean_ctor_set(v_reuseFailAlloc_3638_, 3, v_proofInstInfoFVar_3611_);
lean_ctor_set(v_reuseFailAlloc_3638_, 4, v_letValue_3612_);
lean_ctor_set(v_reuseFailAlloc_3638_, 5, v_inferType_3613_);
lean_ctor_set(v_reuseFailAlloc_3638_, 6, v_getLevel_3614_);
lean_ctor_set(v_reuseFailAlloc_3638_, 7, v_congrInfo_3615_);
lean_ctor_set(v_reuseFailAlloc_3638_, 8, v_defEqI_3616_);
lean_ctor_set(v_reuseFailAlloc_3638_, 9, v_extensions_3617_);
lean_ctor_set(v_reuseFailAlloc_3638_, 10, v_issues_3618_);
lean_ctor_set(v_reuseFailAlloc_3638_, 11, v___x_3631_);
lean_ctor_set(v_reuseFailAlloc_3638_, 12, v_instanceOverrides_3619_);
lean_ctor_set_uint8(v_reuseFailAlloc_3638_, sizeof(void*)*13, v_debug_3620_);
v___x_3633_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3632_;
}
v_reusejp_3632_:
{
lean_object* v___x_3634_; lean_object* v___x_3636_; 
v___x_3634_ = lean_st_ref_put(v_a_3211_, v___x_3633_);
if (v_isShared_3605_ == 0)
{
v___x_3636_ = v___x_3604_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_a_3602_);
v___x_3636_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
return v___x_3636_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 4);
return v___x_3601_;
}
}
else
{
lean_object* v_val_3643_; lean_object* v___x_3645_; uint8_t v_isShared_3646_; uint8_t v_isSharedCheck_3650_; 
lean_dec_ref_known(v_e_3208_, 4);
v_val_3643_ = lean_ctor_get(v___x_3600_, 0);
v_isSharedCheck_3650_ = !lean_is_exclusive(v___x_3600_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3645_ = v___x_3600_;
v_isShared_3646_ = v_isSharedCheck_3650_;
goto v_resetjp_3644_;
}
else
{
lean_inc(v_val_3643_);
lean_dec(v___x_3600_);
v___x_3645_ = lean_box(0);
v_isShared_3646_ = v_isSharedCheck_3650_;
goto v_resetjp_3644_;
}
v_resetjp_3644_:
{
lean_object* v___x_3648_; 
if (v_isShared_3646_ == 0)
{
lean_ctor_set_tag(v___x_3645_, 0);
v___x_3648_ = v___x_3645_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v_val_3643_);
v___x_3648_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
return v___x_3648_;
}
}
}
}
}
case 10:
{
lean_object* v_data_3651_; lean_object* v_expr_3652_; lean_object* v___x_3653_; 
v_data_3651_ = lean_ctor_get(v_e_3208_, 0);
v_expr_3652_ = lean_ctor_get(v_e_3208_, 1);
lean_inc_ref(v_expr_3652_);
v___x_3653_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_expr_3652_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3653_) == 0)
{
lean_object* v_a_3654_; lean_object* v___x_3656_; uint8_t v_isShared_3657_; uint8_t v_isSharedCheck_3668_; 
v_a_3654_ = lean_ctor_get(v___x_3653_, 0);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3653_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3656_ = v___x_3653_;
v_isShared_3657_ = v_isSharedCheck_3668_;
goto v_resetjp_3655_;
}
else
{
lean_inc(v_a_3654_);
lean_dec(v___x_3653_);
v___x_3656_ = lean_box(0);
v_isShared_3657_ = v_isSharedCheck_3668_;
goto v_resetjp_3655_;
}
v_resetjp_3655_:
{
size_t v___x_3658_; size_t v___x_3659_; uint8_t v___x_3660_; 
v___x_3658_ = lean_ptr_addr(v_expr_3652_);
v___x_3659_ = lean_ptr_addr(v_a_3654_);
v___x_3660_ = lean_usize_dec_eq(v___x_3658_, v___x_3659_);
if (v___x_3660_ == 0)
{
lean_object* v___x_3661_; lean_object* v___x_3663_; 
lean_inc(v_data_3651_);
lean_dec_ref_known(v_e_3208_, 2);
v___x_3661_ = l_Lean_Expr_mdata___override(v_data_3651_, v_a_3654_);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 0, v___x_3661_);
v___x_3663_ = v___x_3656_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v___x_3661_);
v___x_3663_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
return v___x_3663_;
}
}
else
{
lean_object* v___x_3666_; 
lean_dec(v_a_3654_);
if (v_isShared_3657_ == 0)
{
lean_ctor_set(v___x_3656_, 0, v_e_3208_);
v___x_3666_ = v___x_3656_;
goto v_reusejp_3665_;
}
else
{
lean_object* v_reuseFailAlloc_3667_; 
v_reuseFailAlloc_3667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3667_, 0, v_e_3208_);
v___x_3666_ = v_reuseFailAlloc_3667_;
goto v_reusejp_3665_;
}
v_reusejp_3665_:
{
return v___x_3666_;
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 2);
return v___x_3653_;
}
}
case 11:
{
if (v_a_3209_ == 0)
{
lean_object* v___x_3669_; lean_object* v_canon_3670_; lean_object* v_cache_3671_; lean_object* v___x_3672_; 
v___x_3669_ = lean_st_ref_get(v_a_3211_);
v_canon_3670_ = lean_ctor_get(v___x_3669_, 11);
lean_inc_ref(v_canon_3670_);
lean_dec(v___x_3669_);
v_cache_3671_ = lean_ctor_get(v_canon_3670_, 0);
lean_inc_ref(v_cache_3671_);
lean_dec_ref(v_canon_3670_);
v___x_3672_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cache_3671_, v_e_3208_);
lean_dec_ref(v_cache_3671_);
if (lean_obj_tag(v___x_3672_) == 0)
{
lean_object* v___x_3673_; 
lean_inc_ref(v_e_3208_);
v___x_3673_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3673_) == 0)
{
lean_object* v_a_3674_; lean_object* v___x_3676_; uint8_t v_isShared_3677_; uint8_t v_isSharedCheck_3714_; 
v_a_3674_ = lean_ctor_get(v___x_3673_, 0);
v_isSharedCheck_3714_ = !lean_is_exclusive(v___x_3673_);
if (v_isSharedCheck_3714_ == 0)
{
v___x_3676_ = v___x_3673_;
v_isShared_3677_ = v_isSharedCheck_3714_;
goto v_resetjp_3675_;
}
else
{
lean_inc(v_a_3674_);
lean_dec(v___x_3673_);
v___x_3676_ = lean_box(0);
v_isShared_3677_ = v_isSharedCheck_3714_;
goto v_resetjp_3675_;
}
v_resetjp_3675_:
{
lean_object* v___x_3678_; lean_object* v_canon_3679_; lean_object* v_share_3680_; lean_object* v_maxFVar_3681_; lean_object* v_proofInstInfo_3682_; lean_object* v_proofInstInfoFVar_3683_; lean_object* v_letValue_3684_; lean_object* v_inferType_3685_; lean_object* v_getLevel_3686_; lean_object* v_congrInfo_3687_; lean_object* v_defEqI_3688_; lean_object* v_extensions_3689_; lean_object* v_issues_3690_; lean_object* v_instanceOverrides_3691_; uint8_t v_debug_3692_; lean_object* v___x_3694_; uint8_t v_isShared_3695_; uint8_t v_isSharedCheck_3713_; 
v___x_3678_ = lean_st_ref_take(v_a_3211_);
v_canon_3679_ = lean_ctor_get(v___x_3678_, 11);
v_share_3680_ = lean_ctor_get(v___x_3678_, 0);
v_maxFVar_3681_ = lean_ctor_get(v___x_3678_, 1);
v_proofInstInfo_3682_ = lean_ctor_get(v___x_3678_, 2);
v_proofInstInfoFVar_3683_ = lean_ctor_get(v___x_3678_, 3);
v_letValue_3684_ = lean_ctor_get(v___x_3678_, 4);
v_inferType_3685_ = lean_ctor_get(v___x_3678_, 5);
v_getLevel_3686_ = lean_ctor_get(v___x_3678_, 6);
v_congrInfo_3687_ = lean_ctor_get(v___x_3678_, 7);
v_defEqI_3688_ = lean_ctor_get(v___x_3678_, 8);
v_extensions_3689_ = lean_ctor_get(v___x_3678_, 9);
v_issues_3690_ = lean_ctor_get(v___x_3678_, 10);
v_instanceOverrides_3691_ = lean_ctor_get(v___x_3678_, 12);
v_debug_3692_ = lean_ctor_get_uint8(v___x_3678_, sizeof(void*)*13);
v_isSharedCheck_3713_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3713_ == 0)
{
v___x_3694_ = v___x_3678_;
v_isShared_3695_ = v_isSharedCheck_3713_;
goto v_resetjp_3693_;
}
else
{
lean_inc(v_instanceOverrides_3691_);
lean_inc(v_canon_3679_);
lean_inc(v_issues_3690_);
lean_inc(v_extensions_3689_);
lean_inc(v_defEqI_3688_);
lean_inc(v_congrInfo_3687_);
lean_inc(v_getLevel_3686_);
lean_inc(v_inferType_3685_);
lean_inc(v_letValue_3684_);
lean_inc(v_proofInstInfoFVar_3683_);
lean_inc(v_proofInstInfo_3682_);
lean_inc(v_maxFVar_3681_);
lean_inc(v_share_3680_);
lean_dec(v___x_3678_);
v___x_3694_ = lean_box(0);
v_isShared_3695_ = v_isSharedCheck_3713_;
goto v_resetjp_3693_;
}
v_resetjp_3693_:
{
lean_object* v_cache_3696_; lean_object* v_cacheInType_3697_; lean_object* v___x_3699_; uint8_t v_isShared_3700_; uint8_t v_isSharedCheck_3712_; 
v_cache_3696_ = lean_ctor_get(v_canon_3679_, 0);
v_cacheInType_3697_ = lean_ctor_get(v_canon_3679_, 1);
v_isSharedCheck_3712_ = !lean_is_exclusive(v_canon_3679_);
if (v_isSharedCheck_3712_ == 0)
{
v___x_3699_ = v_canon_3679_;
v_isShared_3700_ = v_isSharedCheck_3712_;
goto v_resetjp_3698_;
}
else
{
lean_inc(v_cacheInType_3697_);
lean_inc(v_cache_3696_);
lean_dec(v_canon_3679_);
v___x_3699_ = lean_box(0);
v_isShared_3700_ = v_isSharedCheck_3712_;
goto v_resetjp_3698_;
}
v_resetjp_3698_:
{
lean_object* v___x_3701_; lean_object* v___x_3703_; 
lean_inc(v_a_3674_);
v___x_3701_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cache_3696_, v_e_3208_, v_a_3674_);
if (v_isShared_3700_ == 0)
{
lean_ctor_set(v___x_3699_, 0, v___x_3701_);
v___x_3703_ = v___x_3699_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3711_; 
v_reuseFailAlloc_3711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3711_, 0, v___x_3701_);
lean_ctor_set(v_reuseFailAlloc_3711_, 1, v_cacheInType_3697_);
v___x_3703_ = v_reuseFailAlloc_3711_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
lean_object* v___x_3705_; 
if (v_isShared_3695_ == 0)
{
lean_ctor_set(v___x_3694_, 11, v___x_3703_);
v___x_3705_ = v___x_3694_;
goto v_reusejp_3704_;
}
else
{
lean_object* v_reuseFailAlloc_3710_; 
v_reuseFailAlloc_3710_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3710_, 0, v_share_3680_);
lean_ctor_set(v_reuseFailAlloc_3710_, 1, v_maxFVar_3681_);
lean_ctor_set(v_reuseFailAlloc_3710_, 2, v_proofInstInfo_3682_);
lean_ctor_set(v_reuseFailAlloc_3710_, 3, v_proofInstInfoFVar_3683_);
lean_ctor_set(v_reuseFailAlloc_3710_, 4, v_letValue_3684_);
lean_ctor_set(v_reuseFailAlloc_3710_, 5, v_inferType_3685_);
lean_ctor_set(v_reuseFailAlloc_3710_, 6, v_getLevel_3686_);
lean_ctor_set(v_reuseFailAlloc_3710_, 7, v_congrInfo_3687_);
lean_ctor_set(v_reuseFailAlloc_3710_, 8, v_defEqI_3688_);
lean_ctor_set(v_reuseFailAlloc_3710_, 9, v_extensions_3689_);
lean_ctor_set(v_reuseFailAlloc_3710_, 10, v_issues_3690_);
lean_ctor_set(v_reuseFailAlloc_3710_, 11, v___x_3703_);
lean_ctor_set(v_reuseFailAlloc_3710_, 12, v_instanceOverrides_3691_);
lean_ctor_set_uint8(v_reuseFailAlloc_3710_, sizeof(void*)*13, v_debug_3692_);
v___x_3705_ = v_reuseFailAlloc_3710_;
goto v_reusejp_3704_;
}
v_reusejp_3704_:
{
lean_object* v___x_3706_; lean_object* v___x_3708_; 
v___x_3706_ = lean_st_ref_put(v_a_3211_, v___x_3705_);
if (v_isShared_3677_ == 0)
{
v___x_3708_ = v___x_3676_;
goto v_reusejp_3707_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v_a_3674_);
v___x_3708_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3707_;
}
v_reusejp_3707_:
{
return v___x_3708_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3673_;
}
}
else
{
lean_object* v_val_3715_; lean_object* v___x_3717_; uint8_t v_isShared_3718_; uint8_t v_isSharedCheck_3722_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3715_ = lean_ctor_get(v___x_3672_, 0);
v_isSharedCheck_3722_ = !lean_is_exclusive(v___x_3672_);
if (v_isSharedCheck_3722_ == 0)
{
v___x_3717_ = v___x_3672_;
v_isShared_3718_ = v_isSharedCheck_3722_;
goto v_resetjp_3716_;
}
else
{
lean_inc(v_val_3715_);
lean_dec(v___x_3672_);
v___x_3717_ = lean_box(0);
v_isShared_3718_ = v_isSharedCheck_3722_;
goto v_resetjp_3716_;
}
v_resetjp_3716_:
{
lean_object* v___x_3720_; 
if (v_isShared_3718_ == 0)
{
lean_ctor_set_tag(v___x_3717_, 0);
v___x_3720_ = v___x_3717_;
goto v_reusejp_3719_;
}
else
{
lean_object* v_reuseFailAlloc_3721_; 
v_reuseFailAlloc_3721_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3721_, 0, v_val_3715_);
v___x_3720_ = v_reuseFailAlloc_3721_;
goto v_reusejp_3719_;
}
v_reusejp_3719_:
{
return v___x_3720_;
}
}
}
}
else
{
lean_object* v___x_3723_; lean_object* v_canon_3724_; lean_object* v_cacheInType_3725_; lean_object* v___x_3726_; 
v___x_3723_ = lean_st_ref_get(v_a_3211_);
v_canon_3724_ = lean_ctor_get(v___x_3723_, 11);
lean_inc_ref(v_canon_3724_);
lean_dec(v___x_3723_);
v_cacheInType_3725_ = lean_ctor_get(v_canon_3724_, 1);
lean_inc_ref(v_cacheInType_3725_);
lean_dec_ref(v_canon_3724_);
v___x_3726_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_cacheInType_3725_, v_e_3208_);
lean_dec_ref(v_cacheInType_3725_);
if (lean_obj_tag(v___x_3726_) == 0)
{
lean_object* v___x_3727_; 
lean_inc_ref(v_e_3208_);
v___x_3727_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_);
if (lean_obj_tag(v___x_3727_) == 0)
{
lean_object* v_a_3728_; lean_object* v___x_3730_; uint8_t v_isShared_3731_; uint8_t v_isSharedCheck_3768_; 
v_a_3728_ = lean_ctor_get(v___x_3727_, 0);
v_isSharedCheck_3768_ = !lean_is_exclusive(v___x_3727_);
if (v_isSharedCheck_3768_ == 0)
{
v___x_3730_ = v___x_3727_;
v_isShared_3731_ = v_isSharedCheck_3768_;
goto v_resetjp_3729_;
}
else
{
lean_inc(v_a_3728_);
lean_dec(v___x_3727_);
v___x_3730_ = lean_box(0);
v_isShared_3731_ = v_isSharedCheck_3768_;
goto v_resetjp_3729_;
}
v_resetjp_3729_:
{
lean_object* v___x_3732_; lean_object* v_canon_3733_; lean_object* v_share_3734_; lean_object* v_maxFVar_3735_; lean_object* v_proofInstInfo_3736_; lean_object* v_proofInstInfoFVar_3737_; lean_object* v_letValue_3738_; lean_object* v_inferType_3739_; lean_object* v_getLevel_3740_; lean_object* v_congrInfo_3741_; lean_object* v_defEqI_3742_; lean_object* v_extensions_3743_; lean_object* v_issues_3744_; lean_object* v_instanceOverrides_3745_; uint8_t v_debug_3746_; lean_object* v___x_3748_; uint8_t v_isShared_3749_; uint8_t v_isSharedCheck_3767_; 
v___x_3732_ = lean_st_ref_take(v_a_3211_);
v_canon_3733_ = lean_ctor_get(v___x_3732_, 11);
v_share_3734_ = lean_ctor_get(v___x_3732_, 0);
v_maxFVar_3735_ = lean_ctor_get(v___x_3732_, 1);
v_proofInstInfo_3736_ = lean_ctor_get(v___x_3732_, 2);
v_proofInstInfoFVar_3737_ = lean_ctor_get(v___x_3732_, 3);
v_letValue_3738_ = lean_ctor_get(v___x_3732_, 4);
v_inferType_3739_ = lean_ctor_get(v___x_3732_, 5);
v_getLevel_3740_ = lean_ctor_get(v___x_3732_, 6);
v_congrInfo_3741_ = lean_ctor_get(v___x_3732_, 7);
v_defEqI_3742_ = lean_ctor_get(v___x_3732_, 8);
v_extensions_3743_ = lean_ctor_get(v___x_3732_, 9);
v_issues_3744_ = lean_ctor_get(v___x_3732_, 10);
v_instanceOverrides_3745_ = lean_ctor_get(v___x_3732_, 12);
v_debug_3746_ = lean_ctor_get_uint8(v___x_3732_, sizeof(void*)*13);
v_isSharedCheck_3767_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3767_ == 0)
{
v___x_3748_ = v___x_3732_;
v_isShared_3749_ = v_isSharedCheck_3767_;
goto v_resetjp_3747_;
}
else
{
lean_inc(v_instanceOverrides_3745_);
lean_inc(v_canon_3733_);
lean_inc(v_issues_3744_);
lean_inc(v_extensions_3743_);
lean_inc(v_defEqI_3742_);
lean_inc(v_congrInfo_3741_);
lean_inc(v_getLevel_3740_);
lean_inc(v_inferType_3739_);
lean_inc(v_letValue_3738_);
lean_inc(v_proofInstInfoFVar_3737_);
lean_inc(v_proofInstInfo_3736_);
lean_inc(v_maxFVar_3735_);
lean_inc(v_share_3734_);
lean_dec(v___x_3732_);
v___x_3748_ = lean_box(0);
v_isShared_3749_ = v_isSharedCheck_3767_;
goto v_resetjp_3747_;
}
v_resetjp_3747_:
{
lean_object* v_cache_3750_; lean_object* v_cacheInType_3751_; lean_object* v___x_3753_; uint8_t v_isShared_3754_; uint8_t v_isSharedCheck_3766_; 
v_cache_3750_ = lean_ctor_get(v_canon_3733_, 0);
v_cacheInType_3751_ = lean_ctor_get(v_canon_3733_, 1);
v_isSharedCheck_3766_ = !lean_is_exclusive(v_canon_3733_);
if (v_isSharedCheck_3766_ == 0)
{
v___x_3753_ = v_canon_3733_;
v_isShared_3754_ = v_isSharedCheck_3766_;
goto v_resetjp_3752_;
}
else
{
lean_inc(v_cacheInType_3751_);
lean_inc(v_cache_3750_);
lean_dec(v_canon_3733_);
v___x_3753_ = lean_box(0);
v_isShared_3754_ = v_isSharedCheck_3766_;
goto v_resetjp_3752_;
}
v_resetjp_3752_:
{
lean_object* v___x_3755_; lean_object* v___x_3757_; 
lean_inc(v_a_3728_);
v___x_3755_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_cacheInType_3751_, v_e_3208_, v_a_3728_);
if (v_isShared_3754_ == 0)
{
lean_ctor_set(v___x_3753_, 1, v___x_3755_);
v___x_3757_ = v___x_3753_;
goto v_reusejp_3756_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_cache_3750_);
lean_ctor_set(v_reuseFailAlloc_3765_, 1, v___x_3755_);
v___x_3757_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3756_;
}
v_reusejp_3756_:
{
lean_object* v___x_3759_; 
if (v_isShared_3749_ == 0)
{
lean_ctor_set(v___x_3748_, 11, v___x_3757_);
v___x_3759_ = v___x_3748_;
goto v_reusejp_3758_;
}
else
{
lean_object* v_reuseFailAlloc_3764_; 
v_reuseFailAlloc_3764_ = lean_alloc_ctor(0, 13, 1);
lean_ctor_set(v_reuseFailAlloc_3764_, 0, v_share_3734_);
lean_ctor_set(v_reuseFailAlloc_3764_, 1, v_maxFVar_3735_);
lean_ctor_set(v_reuseFailAlloc_3764_, 2, v_proofInstInfo_3736_);
lean_ctor_set(v_reuseFailAlloc_3764_, 3, v_proofInstInfoFVar_3737_);
lean_ctor_set(v_reuseFailAlloc_3764_, 4, v_letValue_3738_);
lean_ctor_set(v_reuseFailAlloc_3764_, 5, v_inferType_3739_);
lean_ctor_set(v_reuseFailAlloc_3764_, 6, v_getLevel_3740_);
lean_ctor_set(v_reuseFailAlloc_3764_, 7, v_congrInfo_3741_);
lean_ctor_set(v_reuseFailAlloc_3764_, 8, v_defEqI_3742_);
lean_ctor_set(v_reuseFailAlloc_3764_, 9, v_extensions_3743_);
lean_ctor_set(v_reuseFailAlloc_3764_, 10, v_issues_3744_);
lean_ctor_set(v_reuseFailAlloc_3764_, 11, v___x_3757_);
lean_ctor_set(v_reuseFailAlloc_3764_, 12, v_instanceOverrides_3745_);
lean_ctor_set_uint8(v_reuseFailAlloc_3764_, sizeof(void*)*13, v_debug_3746_);
v___x_3759_ = v_reuseFailAlloc_3764_;
goto v_reusejp_3758_;
}
v_reusejp_3758_:
{
lean_object* v___x_3760_; lean_object* v___x_3762_; 
v___x_3760_ = lean_st_ref_put(v_a_3211_, v___x_3759_);
if (v_isShared_3731_ == 0)
{
v___x_3762_ = v___x_3730_;
goto v_reusejp_3761_;
}
else
{
lean_object* v_reuseFailAlloc_3763_; 
v_reuseFailAlloc_3763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3763_, 0, v_a_3728_);
v___x_3762_ = v_reuseFailAlloc_3763_;
goto v_reusejp_3761_;
}
v_reusejp_3761_:
{
return v___x_3762_;
}
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_e_3208_, 3);
return v___x_3727_;
}
}
else
{
lean_object* v_val_3769_; lean_object* v___x_3771_; uint8_t v_isShared_3772_; uint8_t v_isSharedCheck_3776_; 
lean_dec_ref_known(v_e_3208_, 3);
v_val_3769_ = lean_ctor_get(v___x_3726_, 0);
v_isSharedCheck_3776_ = !lean_is_exclusive(v___x_3726_);
if (v_isSharedCheck_3776_ == 0)
{
v___x_3771_ = v___x_3726_;
v_isShared_3772_ = v_isSharedCheck_3776_;
goto v_resetjp_3770_;
}
else
{
lean_inc(v_val_3769_);
lean_dec(v___x_3726_);
v___x_3771_ = lean_box(0);
v_isShared_3772_ = v_isSharedCheck_3776_;
goto v_resetjp_3770_;
}
v_resetjp_3770_:
{
lean_object* v___x_3774_; 
if (v_isShared_3772_ == 0)
{
lean_ctor_set_tag(v___x_3771_, 0);
v___x_3774_ = v___x_3771_;
goto v_reusejp_3773_;
}
else
{
lean_object* v_reuseFailAlloc_3775_; 
v_reuseFailAlloc_3775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3775_, 0, v_val_3769_);
v___x_3774_ = v_reuseFailAlloc_3775_;
goto v_reusejp_3773_;
}
v_reusejp_3773_:
{
return v___x_3774_;
}
}
}
}
}
default: 
{
lean_object* v___x_3777_; 
v___x_3777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3777_, 0, v_e_3208_);
return v___x_3777_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(lean_object* v_e_3778_, uint8_t v_a_3779_, lean_object* v_a_3780_, lean_object* v_a_3781_, lean_object* v_a_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_, lean_object* v_a_3785_){
_start:
{
if (v_a_3779_ == 0)
{
uint8_t v___x_3787_; lean_object* v___x_3788_; 
v___x_3787_ = 1;
lean_inc_ref(v_e_3778_);
v___x_3788_ = l_Lean_Meta_isProp(v_e_3778_, v_a_3782_, v_a_3783_, v_a_3784_, v_a_3785_);
if (lean_obj_tag(v___x_3788_) == 0)
{
lean_object* v_a_3789_; uint8_t v___x_3790_; 
v_a_3789_ = lean_ctor_get(v___x_3788_, 0);
lean_inc(v_a_3789_);
lean_dec_ref_known(v___x_3788_, 1);
v___x_3790_ = lean_unbox(v_a_3789_);
lean_dec(v_a_3789_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3791_; 
v___x_3791_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3778_, v___x_3787_, v_a_3780_, v_a_3781_, v_a_3782_, v_a_3783_, v_a_3784_, v_a_3785_);
return v___x_3791_;
}
else
{
lean_object* v___x_3792_; 
v___x_3792_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3778_, v_a_3779_, v_a_3780_, v_a_3781_, v_a_3782_, v_a_3783_, v_a_3784_, v_a_3785_);
return v___x_3792_;
}
}
else
{
lean_object* v_a_3793_; lean_object* v___x_3795_; uint8_t v_isShared_3796_; uint8_t v_isSharedCheck_3800_; 
lean_dec_ref(v_e_3778_);
v_a_3793_ = lean_ctor_get(v___x_3788_, 0);
v_isSharedCheck_3800_ = !lean_is_exclusive(v___x_3788_);
if (v_isSharedCheck_3800_ == 0)
{
v___x_3795_ = v___x_3788_;
v_isShared_3796_ = v_isSharedCheck_3800_;
goto v_resetjp_3794_;
}
else
{
lean_inc(v_a_3793_);
lean_dec(v___x_3788_);
v___x_3795_ = lean_box(0);
v_isShared_3796_ = v_isSharedCheck_3800_;
goto v_resetjp_3794_;
}
v_resetjp_3794_:
{
lean_object* v___x_3798_; 
if (v_isShared_3796_ == 0)
{
v___x_3798_ = v___x_3795_;
goto v_reusejp_3797_;
}
else
{
lean_object* v_reuseFailAlloc_3799_; 
v_reuseFailAlloc_3799_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3799_, 0, v_a_3793_);
v___x_3798_ = v_reuseFailAlloc_3799_;
goto v_reusejp_3797_;
}
v_reusejp_3797_:
{
return v___x_3798_;
}
}
}
}
else
{
lean_object* v___x_3801_; 
v___x_3801_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_3778_, v_a_3779_, v_a_3780_, v_a_3781_, v_a_3782_, v_a_3783_, v_a_3784_, v_a_3785_);
return v___x_3801_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(lean_object* v_fvars_3802_, lean_object* v_e_3803_, uint8_t v_a_3804_, lean_object* v_a_3805_, lean_object* v_a_3806_, lean_object* v_a_3807_, lean_object* v_a_3808_, lean_object* v_a_3809_, lean_object* v_a_3810_){
_start:
{
if (lean_obj_tag(v_e_3803_) == 7)
{
lean_object* v_binderName_3812_; lean_object* v_binderType_3813_; lean_object* v_body_3814_; uint8_t v_binderInfo_3815_; lean_object* v___f_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; 
v_binderName_3812_ = lean_ctor_get(v_e_3803_, 0);
lean_inc(v_binderName_3812_);
v_binderType_3813_ = lean_ctor_get(v_e_3803_, 1);
lean_inc_ref(v_binderType_3813_);
v_body_3814_ = lean_ctor_get(v_e_3803_, 2);
lean_inc_ref(v_body_3814_);
v_binderInfo_3815_ = lean_ctor_get_uint8(v_e_3803_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3803_, 3);
lean_inc_ref(v_fvars_3802_);
v___f_3816_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0___boxed), 11, 2);
lean_closure_set(v___f_3816_, 0, v_fvars_3802_);
lean_closure_set(v___f_3816_, 1, v_body_3814_);
v___x_3817_ = lean_expr_instantiate_rev(v_binderType_3813_, v_fvars_3802_);
lean_dec_ref(v_fvars_3802_);
lean_dec_ref(v_binderType_3813_);
v___x_3818_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3817_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
if (lean_obj_tag(v___x_3818_) == 0)
{
lean_object* v_a_3819_; uint8_t v___x_3820_; lean_object* v___x_3821_; 
v_a_3819_ = lean_ctor_get(v___x_3818_, 0);
lean_inc(v_a_3819_);
lean_dec_ref_known(v___x_3818_, 1);
v___x_3820_ = 0;
v___x_3821_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(v_binderName_3812_, v_binderInfo_3815_, v_a_3819_, v___f_3816_, v___x_3820_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
return v___x_3821_;
}
else
{
lean_dec_ref(v___f_3816_);
lean_dec(v_binderName_3812_);
return v___x_3818_;
}
}
else
{
lean_object* v___x_3822_; lean_object* v___x_3823_; 
v___x_3822_ = lean_expr_instantiate_rev(v_e_3803_, v_fvars_3802_);
lean_dec_ref(v_e_3803_);
v___x_3823_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v___x_3822_, v_a_3804_, v_a_3805_, v_a_3806_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
if (lean_obj_tag(v___x_3823_) == 0)
{
lean_object* v_a_3824_; uint8_t v___x_3825_; uint8_t v___x_3826_; uint8_t v___x_3827_; lean_object* v___x_3828_; 
v_a_3824_ = lean_ctor_get(v___x_3823_, 0);
lean_inc(v_a_3824_);
lean_dec_ref_known(v___x_3823_, 1);
v___x_3825_ = 0;
v___x_3826_ = 1;
v___x_3827_ = 1;
v___x_3828_ = l_Lean_Meta_mkForallFVars(v_fvars_3802_, v_a_3824_, v___x_3825_, v___x_3826_, v___x_3826_, v___x_3827_, v_a_3807_, v_a_3808_, v_a_3809_, v_a_3810_);
lean_dec_ref(v_fvars_3802_);
return v___x_3828_;
}
else
{
lean_dec_ref(v_fvars_3802_);
return v___x_3823_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___lam__0(lean_object* v_fvars_3829_, lean_object* v_body_3830_, lean_object* v_x_3831_, uint8_t v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_){
_start:
{
lean_object* v___x_3840_; lean_object* v___x_3841_; 
v___x_3840_ = lean_array_push(v_fvars_3829_, v_x_3831_);
v___x_3841_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v___x_3840_, v_body_3830_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_);
return v___x_3841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost___boxed(lean_object* v_e_3842_, lean_object* v_a_3843_, lean_object* v_a_3844_, lean_object* v_a_3845_, lean_object* v_a_3846_, lean_object* v_a_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_){
_start:
{
uint8_t v_a_boxed_3851_; lean_object* v_res_3852_; 
v_a_boxed_3851_ = lean_unbox(v_a_3843_);
v_res_3852_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppAndPost(v_e_3842_, v_a_boxed_3851_, v_a_3844_, v_a_3845_, v_a_3846_, v_a_3847_, v_a_3848_, v_a_3849_);
lean_dec(v_a_3849_);
lean_dec_ref(v_a_3848_);
lean_dec(v_a_3847_);
lean_dec_ref(v_a_3846_);
lean_dec(v_a_3845_);
lean_dec_ref(v_a_3844_);
return v_res_3852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27___boxed(lean_object* v_e_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_, lean_object* v_a_3858_, lean_object* v_a_3859_, lean_object* v_a_3860_, lean_object* v_a_3861_){
_start:
{
uint8_t v_a_boxed_3862_; lean_object* v_res_3863_; 
v_a_boxed_3862_ = lean_unbox(v_a_3854_);
v_res_3863_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType_x27(v_e_3853_, v_a_boxed_3862_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_, v_a_3860_);
lean_dec(v_a_3860_);
lean_dec_ref(v_a_3859_);
lean_dec(v_a_3858_);
lean_dec_ref(v_a_3857_);
lean_dec(v_a_3856_);
lean_dec_ref(v_a_3855_);
return v_res_3863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault___boxed(lean_object* v_e_3864_, lean_object* v_a_3865_, lean_object* v_a_3866_, lean_object* v_a_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_){
_start:
{
uint8_t v_a_boxed_3873_; lean_object* v_res_3874_; 
v_a_boxed_3873_ = lean_unbox(v_a_3865_);
v_res_3874_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault(v_e_3864_, v_a_boxed_3873_, v_a_3866_, v_a_3867_, v_a_3868_, v_a_3869_, v_a_3870_, v_a_3871_);
lean_dec(v_a_3871_);
lean_dec_ref(v_a_3870_);
lean_dec(v_a_3869_);
lean_dec_ref(v_a_3868_);
lean_dec(v_a_3867_);
lean_dec_ref(v_a_3866_);
return v_res_3874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst___boxed(lean_object* v_ofNat_3875_, lean_object* v_00_u03b1_3876_, lean_object* v_n_3877_, lean_object* v_inst_3878_, lean_object* v_a_3879_, lean_object* v_a_3880_, lean_object* v_a_3881_, lean_object* v_a_3882_, lean_object* v_a_3883_, lean_object* v_a_3884_, lean_object* v_a_3885_, lean_object* v_a_3886_){
_start:
{
uint8_t v_a_boxed_3887_; lean_object* v_res_3888_; 
v_a_boxed_3887_ = lean_unbox(v_a_3879_);
v_res_3888_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonOfNatInst(v_ofNat_3875_, v_00_u03b1_3876_, v_n_3877_, v_inst_3878_, v_a_boxed_3887_, v_a_3880_, v_a_3881_, v_a_3882_, v_a_3883_, v_a_3884_, v_a_3885_);
lean_dec(v_a_3885_);
lean_dec_ref(v_a_3884_);
lean_dec(v_a_3883_);
lean_dec_ref(v_a_3882_);
lean_dec(v_a_3881_);
lean_dec_ref(v_a_3880_);
lean_dec_ref(v_ofNat_3875_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda___boxed(lean_object* v_e_3889_, lean_object* v_a_3890_, lean_object* v_a_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_, lean_object* v_a_3895_, lean_object* v_a_3896_, lean_object* v_a_3897_){
_start:
{
uint8_t v_a_boxed_3898_; lean_object* v_res_3899_; 
v_a_boxed_3898_ = lean_unbox(v_a_3890_);
v_res_3899_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambda(v_e_3889_, v_a_boxed_3898_, v_a_3891_, v_a_3892_, v_a_3893_, v_a_3894_, v_a_3895_, v_a_3896_);
lean_dec(v_a_3896_);
lean_dec_ref(v_a_3895_);
lean_dec(v_a_3894_);
lean_dec_ref(v_a_3893_);
lean_dec(v_a_3892_);
lean_dec_ref(v_a_3891_);
return v_res_3899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType___boxed(lean_object* v_e_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_, lean_object* v_a_3905_, lean_object* v_a_3906_, lean_object* v_a_3907_, lean_object* v_a_3908_){
_start:
{
uint8_t v_a_boxed_3909_; lean_object* v_res_3910_; 
v_a_boxed_3909_ = lean_unbox(v_a_3901_);
v_res_3910_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInsideType(v_e_3900_, v_a_boxed_3909_, v_a_3902_, v_a_3903_, v_a_3904_, v_a_3905_, v_a_3906_, v_a_3907_);
lean_dec(v_a_3907_);
lean_dec_ref(v_a_3906_);
lean_dec(v_a_3905_);
lean_dec_ref(v_a_3904_);
lean_dec(v_a_3903_);
lean_dec_ref(v_a_3902_);
return v_res_3910_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall___boxed(lean_object* v_fvars_3911_, lean_object* v_e_3912_, lean_object* v_a_3913_, lean_object* v_a_3914_, lean_object* v_a_3915_, lean_object* v_a_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_){
_start:
{
uint8_t v_a_boxed_3921_; lean_object* v_res_3922_; 
v_a_boxed_3921_ = lean_unbox(v_a_3913_);
v_res_3922_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonForall(v_fvars_3911_, v_e_3912_, v_a_boxed_3921_, v_a_3914_, v_a_3915_, v_a_3916_, v_a_3917_, v_a_3918_, v_a_3919_);
lean_dec(v_a_3919_);
lean_dec_ref(v_a_3918_);
lean_dec(v_a_3917_);
lean_dec_ref(v_a_3916_);
lean_dec(v_a_3915_);
lean_dec_ref(v_a_3914_);
return v_res_3922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop___boxed(lean_object* v_fvars_3923_, lean_object* v_e_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_){
_start:
{
uint8_t v_a_boxed_3933_; lean_object* v_res_3934_; 
v_a_boxed_3933_ = lean_unbox(v_a_3925_);
v_res_3934_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop(v_fvars_3923_, v_e_3924_, v_a_boxed_3933_, v_a_3926_, v_a_3927_, v_a_3928_, v_a_3929_, v_a_3930_, v_a_3931_);
lean_dec(v_a_3931_);
lean_dec_ref(v_a_3930_);
lean_dec(v_a_3929_);
lean_dec_ref(v_a_3928_);
lean_dec(v_a_3927_);
lean_dec_ref(v_a_3926_);
return v_res_3934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27___boxed(lean_object* v_e_3935_, lean_object* v_report_3936_, lean_object* v_a_3937_, lean_object* v_a_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_){
_start:
{
uint8_t v_report_boxed_3945_; uint8_t v_a_boxed_3946_; lean_object* v_res_3947_; 
v_report_boxed_3945_ = lean_unbox(v_report_3936_);
v_a_boxed_3946_ = lean_unbox(v_a_3937_);
v_res_3947_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst_x27(v_e_3935_, v_report_boxed_3945_, v_a_boxed_3946_, v_a_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_);
lean_dec(v_a_3943_);
lean_dec_ref(v_a_3942_);
lean_dec(v_a_3941_);
lean_dec_ref(v_a_3940_);
lean_dec(v_a_3939_);
lean_dec_ref(v_a_3938_);
return v_res_3947_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch___boxed(lean_object* v_e_3948_, lean_object* v_a_3949_, lean_object* v_a_3950_, lean_object* v_a_3951_, lean_object* v_a_3952_, lean_object* v_a_3953_, lean_object* v_a_3954_, lean_object* v_a_3955_, lean_object* v_a_3956_){
_start:
{
uint8_t v_a_boxed_3957_; lean_object* v_res_3958_; 
v_a_boxed_3957_ = lean_unbox(v_a_3949_);
v_res_3958_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonMatch(v_e_3948_, v_a_boxed_3957_, v_a_3950_, v_a_3951_, v_a_3952_, v_a_3953_, v_a_3954_, v_a_3955_);
lean_dec(v_a_3955_);
lean_dec_ref(v_a_3954_);
lean_dec(v_a_3953_);
lean_dec_ref(v_a_3952_);
lean_dec(v_a_3951_);
lean_dec_ref(v_a_3950_);
return v_res_3958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet___boxed(lean_object* v_fvars_3959_, lean_object* v_e_3960_, lean_object* v_a_3961_, lean_object* v_a_3962_, lean_object* v_a_3963_, lean_object* v_a_3964_, lean_object* v_a_3965_, lean_object* v_a_3966_, lean_object* v_a_3967_, lean_object* v_a_3968_){
_start:
{
uint8_t v_a_boxed_3969_; lean_object* v_res_3970_; 
v_a_boxed_3969_ = lean_unbox(v_a_3961_);
v_res_3970_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet(v_fvars_3959_, v_e_3960_, v_a_boxed_3969_, v_a_3962_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_, v_a_3967_);
lean_dec(v_a_3967_);
lean_dec_ref(v_a_3966_);
lean_dec(v_a_3965_);
lean_dec_ref(v_a_3964_);
lean_dec(v_a_3963_);
lean_dec_ref(v_a_3962_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond___boxed(lean_object* v_f_3971_, lean_object* v_00_u03b1_3972_, lean_object* v_c_3973_, lean_object* v_a_3974_, lean_object* v_b_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_, lean_object* v_a_3980_, lean_object* v_a_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_){
_start:
{
uint8_t v_a_boxed_3984_; lean_object* v_res_3985_; 
v_a_boxed_3984_ = lean_unbox(v_a_3976_);
v_res_3985_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonCond(v_f_3971_, v_00_u03b1_3972_, v_c_3973_, v_a_3974_, v_b_3975_, v_a_boxed_3984_, v_a_3977_, v_a_3978_, v_a_3979_, v_a_3980_, v_a_3981_, v_a_3982_);
lean_dec(v_a_3982_);
lean_dec_ref(v_a_3981_);
lean_dec(v_a_3980_);
lean_dec_ref(v_a_3979_);
lean_dec(v_a_3978_);
lean_dec_ref(v_a_3977_);
return v_res_3985_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte___boxed(lean_object* v_f_3986_, lean_object* v_00_u03b1_3987_, lean_object* v_c_3988_, lean_object* v_inst_3989_, lean_object* v_a_3990_, lean_object* v_b_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_){
_start:
{
uint8_t v_a_boxed_4000_; lean_object* v_res_4001_; 
v_a_boxed_4000_ = lean_unbox(v_a_3992_);
v_res_4001_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonIte(v_f_3986_, v_00_u03b1_3987_, v_c_3988_, v_inst_3989_, v_a_3990_, v_b_3991_, v_a_boxed_4000_, v_a_3993_, v_a_3994_, v_a_3995_, v_a_3996_, v_a_3997_, v_a_3998_);
lean_dec(v_a_3998_);
lean_dec_ref(v_a_3997_);
lean_dec(v_a_3996_);
lean_dec_ref(v_a_3995_);
lean_dec(v_a_3994_);
lean_dec_ref(v_a_3993_);
return v_res_4001_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore___boxed(lean_object* v_e_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_){
_start:
{
uint8_t v_a_boxed_4011_; lean_object* v_res_4012_; 
v_a_boxed_4011_ = lean_unbox(v_a_4003_);
v_res_4012_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDecCore(v_e_4002_, v_a_boxed_4011_, v_a_4004_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_);
lean_dec(v_a_4009_);
lean_dec_ref(v_a_4008_);
lean_dec(v_a_4007_);
lean_dec_ref(v_a_4006_);
lean_dec(v_a_4005_);
lean_dec_ref(v_a_4004_);
return v_res_4012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj___boxed(lean_object* v_e_4013_, lean_object* v_a_4014_, lean_object* v_a_4015_, lean_object* v_a_4016_, lean_object* v_a_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_){
_start:
{
uint8_t v_a_boxed_4022_; lean_object* v_res_4023_; 
v_a_boxed_4022_ = lean_unbox(v_a_4014_);
v_res_4023_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonProj(v_e_4013_, v_a_boxed_4022_, v_a_4015_, v_a_4016_, v_a_4017_, v_a_4018_, v_a_4019_, v_a_4020_);
lean_dec(v_a_4020_);
lean_dec_ref(v_a_4019_);
lean_dec(v_a_4018_);
lean_dec_ref(v_a_4017_);
lean_dec(v_a_4016_);
lean_dec_ref(v_a_4015_);
return v_res_4023_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27___boxed(lean_object* v_g_4024_, lean_object* v_prop_4025_, lean_object* v_inst_4026_, lean_object* v_e_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_){
_start:
{
uint8_t v_a_boxed_4036_; lean_object* v_res_4037_; 
v_a_boxed_4036_ = lean_unbox(v_a_4028_);
v_res_4037_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec_x27(v_g_4024_, v_prop_4025_, v_inst_4026_, v_e_4027_, v_a_boxed_4036_, v_a_4029_, v_a_4030_, v_a_4031_, v_a_4032_, v_a_4033_, v_a_4034_);
lean_dec(v_a_4034_);
lean_dec_ref(v_a_4033_);
lean_dec(v_a_4032_);
lean_dec_ref(v_a_4031_);
lean_dec(v_a_4030_);
lean_dec_ref(v_a_4029_);
return v_res_4037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst___boxed(lean_object* v_e_4038_, lean_object* v_report_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_){
_start:
{
uint8_t v_report_boxed_4048_; uint8_t v_a_boxed_4049_; lean_object* v_res_4050_; 
v_report_boxed_4048_ = lean_unbox(v_report_4039_);
v_a_boxed_4049_ = lean_unbox(v_a_4040_);
v_res_4050_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInst(v_e_4038_, v_report_boxed_4048_, v_a_boxed_4049_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_);
lean_dec(v_a_4046_);
lean_dec_ref(v_a_4045_);
lean_dec(v_a_4044_);
lean_dec_ref(v_a_4043_);
lean_dec(v_a_4042_);
lean_dec_ref(v_a_4041_);
return v_res_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec___boxed(lean_object* v_g_4051_, lean_object* v_prop_4052_, lean_object* v_h_4053_, lean_object* v_e_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_){
_start:
{
uint8_t v_a_boxed_4063_; lean_object* v_res_4064_; 
v_a_boxed_4063_ = lean_unbox(v_a_4055_);
v_res_4064_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstDec(v_g_4051_, v_prop_4052_, v_h_4053_, v_e_4054_, v_a_boxed_4063_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_);
lean_dec(v_a_4061_);
lean_dec_ref(v_a_4060_);
lean_dec(v_a_4059_);
lean_dec_ref(v_a_4058_);
lean_dec(v_a_4057_);
lean_dec_ref(v_a_4056_);
return v_res_4064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore___boxed(lean_object* v_e_4065_, lean_object* v_type_4066_, lean_object* v_report_4067_, lean_object* v_a_4068_, lean_object* v_a_4069_, lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_){
_start:
{
uint8_t v_report_boxed_4076_; uint8_t v_a_boxed_4077_; lean_object* v_res_4078_; 
v_report_boxed_4076_ = lean_unbox(v_report_4067_);
v_a_boxed_4077_ = lean_unbox(v_a_4068_);
v_res_4078_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstCore(v_e_4065_, v_type_4066_, v_report_boxed_4076_, v_a_boxed_4077_, v_a_4069_, v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_, v_a_4074_);
lean_dec(v_a_4074_);
lean_dec_ref(v_a_4073_);
lean_dec(v_a_4072_);
lean_dec_ref(v_a_4071_);
lean_dec(v_a_4070_);
lean_dec_ref(v_a_4069_);
return v_res_4078_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp___boxed(lean_object* v_e_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_, lean_object* v_a_4084_, lean_object* v_a_4085_, lean_object* v_a_4086_, lean_object* v_a_4087_){
_start:
{
uint8_t v_a_boxed_4088_; lean_object* v_res_4089_; 
v_a_boxed_4088_ = lean_unbox(v_a_4080_);
v_res_4089_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp(v_e_4079_, v_a_boxed_4088_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_, v_a_4085_, v_a_4086_);
lean_dec(v_a_4086_);
lean_dec_ref(v_a_4085_);
lean_dec(v_a_4084_);
lean_dec_ref(v_a_4083_);
lean_dec(v_a_4082_);
lean_dec_ref(v_a_4081_);
return v_res_4089_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___boxed(lean_object* v_upperBound_4090_, lean_object* v___x_4091_, lean_object* v_f_4092_, lean_object* v___x_4093_, lean_object* v_a_4094_, lean_object* v_b_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_, lean_object* v___y_4103_){
_start:
{
uint8_t v___y_70267__boxed_4104_; lean_object* v_res_4105_; 
v___y_70267__boxed_4104_ = lean_unbox(v___y_4096_);
v_res_4105_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v_upperBound_4090_, v___x_4091_, v_f_4092_, v___x_4093_, v_a_4094_, v_b_4095_, v___y_70267__boxed_4104_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_, v___y_4102_);
lean_dec(v___y_4102_);
lean_dec_ref(v___y_4101_);
lean_dec(v___y_4100_);
lean_dec_ref(v___y_4099_);
lean_dec(v___y_4098_);
lean_dec_ref(v___y_4097_);
lean_dec_ref(v___x_4093_);
lean_dec_ref(v_f_4092_);
lean_dec(v___x_4091_);
lean_dec(v_upperBound_4090_);
return v_res_4105_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp___boxed(lean_object* v_g_4106_, lean_object* v_prop_4107_, lean_object* v_h_4108_, lean_object* v_e_4109_, lean_object* v_a_4110_, lean_object* v_a_4111_, lean_object* v_a_4112_, lean_object* v_a_4113_, lean_object* v_a_4114_, lean_object* v_a_4115_, lean_object* v_a_4116_, lean_object* v_a_4117_){
_start:
{
uint8_t v_a_boxed_4118_; lean_object* v_res_4119_; 
v_a_boxed_4118_ = lean_unbox(v_a_4110_);
v_res_4119_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonInstProp(v_g_4106_, v_prop_4107_, v_h_4108_, v_e_4109_, v_a_boxed_4118_, v_a_4111_, v_a_4112_, v_a_4113_, v_a_4114_, v_a_4115_, v_a_4116_);
lean_dec(v_a_4116_);
lean_dec_ref(v_a_4115_);
lean_dec(v_a_4114_);
lean_dec_ref(v_a_4113_);
lean_dec(v_a_4112_);
lean_dec_ref(v_a_4111_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce___boxed(lean_object* v_e_4120_, lean_object* v_a_4121_, lean_object* v_a_4122_, lean_object* v_a_4123_, lean_object* v_a_4124_, lean_object* v_a_4125_, lean_object* v_a_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_){
_start:
{
uint8_t v_a_boxed_4129_; lean_object* v_res_4130_; 
v_a_boxed_4129_ = lean_unbox(v_a_4121_);
v_res_4130_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce(v_e_4120_, v_a_boxed_4129_, v_a_4122_, v_a_4123_, v_a_4124_, v_a_4125_, v_a_4126_, v_a_4127_);
lean_dec(v_a_4127_);
lean_dec_ref(v_a_4126_);
lean_dec(v_a_4125_);
lean_dec_ref(v_a_4124_);
lean_dec(v_a_4123_);
lean_dec_ref(v_a_4122_);
return v_res_4130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13___boxed(lean_object* v_e_4131_, lean_object* v_x_4132_, lean_object* v_x_4133_, lean_object* v_x_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_, lean_object* v___y_4139_, lean_object* v___y_4140_, lean_object* v___y_4141_, lean_object* v___y_4142_){
_start:
{
uint8_t v___y_70443__boxed_4143_; lean_object* v_res_4144_; 
v___y_70443__boxed_4143_ = lean_unbox(v___y_4135_);
v_res_4144_ = l_Lean_Expr_withAppAux___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__13(v_e_4131_, v_x_4132_, v_x_4133_, v_x_4134_, v___y_70443__boxed_4143_, v___y_4136_, v___y_4137_, v___y_4138_, v___y_4139_, v___y_4140_, v___y_4141_);
lean_dec(v___y_4141_);
lean_dec_ref(v___y_4140_);
lean_dec(v___y_4139_);
lean_dec_ref(v___y_4138_);
lean_dec(v___y_4137_);
lean_dec_ref(v___y_4136_);
return v_res_4144_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_4145_ = _args[0];
lean_object* v_snd_4146_ = _args[1];
lean_object* v_a_4147_ = _args[2];
lean_object* v___x_4148_ = _args[3];
lean_object* v_fst_4149_ = _args[4];
lean_object* v_f_4150_ = _args[5];
lean_object* v___x_4151_ = _args[6];
lean_object* v___x_4152_ = _args[7];
lean_object* v___x_4153_ = _args[8];
lean_object* v_____r_4154_ = _args[9];
lean_object* v___y_4155_ = _args[10];
lean_object* v___y_4156_ = _args[11];
lean_object* v___y_4157_ = _args[12];
lean_object* v___y_4158_ = _args[13];
lean_object* v___y_4159_ = _args[14];
lean_object* v___y_4160_ = _args[15];
lean_object* v___y_4161_ = _args[16];
lean_object* v___y_4162_ = _args[17];
_start:
{
uint8_t v___x_70536__boxed_4163_; uint8_t v___y_70541__boxed_4164_; lean_object* v_res_4165_; 
v___x_70536__boxed_4163_ = lean_unbox(v___x_4148_);
v___y_70541__boxed_4164_ = lean_unbox(v___y_4155_);
v_res_4165_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg___lam__0(v___x_4145_, v_snd_4146_, v_a_4147_, v___x_70536__boxed_4163_, v_fst_4149_, v_f_4150_, v___x_4151_, v___x_4152_, v___x_4153_, v_____r_4154_, v___y_70541__boxed_4164_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_);
lean_dec(v___y_4161_);
lean_dec_ref(v___y_4160_);
lean_dec(v___y_4159_);
lean_dec_ref(v___y_4158_);
lean_dec(v___y_4157_);
lean_dec_ref(v___y_4156_);
lean_dec_ref(v___x_4153_);
lean_dec_ref(v___x_4152_);
lean_dec(v___x_4151_);
lean_dec_ref(v_f_4150_);
lean_dec(v_a_4147_);
return v_res_4165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon___boxed(lean_object* v_e_4166_, lean_object* v_a_4167_, lean_object* v_a_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_){
_start:
{
uint8_t v_a_boxed_4175_; lean_object* v_res_4176_; 
v_a_boxed_4175_ = lean_unbox(v_a_4167_);
v_res_4176_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_4166_, v_a_boxed_4175_, v_a_4168_, v_a_4169_, v_a_4170_, v_a_4171_, v_a_4172_, v_a_4173_);
lean_dec(v_a_4173_);
lean_dec_ref(v_a_4172_);
lean_dec(v_a_4171_);
lean_dec_ref(v_a_4170_);
lean_dec(v_a_4169_);
lean_dec_ref(v_a_4168_);
return v_res_4176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(lean_object* v_declName_4177_, uint8_t v___y_4178_, lean_object* v___y_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_){
_start:
{
lean_object* v___x_4186_; 
v___x_4186_ = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___redArg(v_declName_4177_, v___y_4184_);
return v___x_4186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6___boxed(lean_object* v_declName_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_, lean_object* v___y_4195_){
_start:
{
uint8_t v___y_73270__boxed_4196_; lean_object* v_res_4197_; 
v___y_73270__boxed_4196_ = lean_unbox(v___y_4188_);
v_res_4197_ = l_Lean_Meta_isMatcher___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonApp_spec__6(v_declName_4187_, v___y_73270__boxed_4196_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
lean_dec(v___y_4194_);
lean_dec_ref(v___y_4193_);
lean_dec(v___y_4192_);
lean_dec_ref(v___y_4191_);
lean_dec(v___y_4190_);
lean_dec_ref(v___y_4189_);
return v_res_4197_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(lean_object* v_declName_4198_, uint8_t v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_){
_start:
{
lean_object* v___x_4207_; 
v___x_4207_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___redArg(v_declName_4198_, v___y_4205_);
return v___x_4207_;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9___boxed(lean_object* v_declName_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_){
_start:
{
uint8_t v___y_73296__boxed_4217_; lean_object* v_res_4218_; 
v___y_73296__boxed_4217_ = lean_unbox(v___y_4209_);
v_res_4218_ = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_postReduce_spec__9(v_declName_4208_, v___y_73296__boxed_4217_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_);
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4212_);
lean_dec(v___y_4211_);
lean_dec_ref(v___y_4210_);
return v_res_4218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27(lean_object* v_00_u03b1_4219_, lean_object* v_name_4220_, lean_object* v_type_4221_, lean_object* v_val_4222_, lean_object* v_k_4223_, uint8_t v_nondep_4224_, uint8_t v_kind_4225_, uint8_t v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_){
_start:
{
lean_object* v___x_4234_; 
v___x_4234_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___redArg(v_name_4220_, v_type_4221_, v_val_4222_, v_k_4223_, v_nondep_4224_, v_kind_4225_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
return v___x_4234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27___boxed(lean_object* v_00_u03b1_4235_, lean_object* v_name_4236_, lean_object* v_type_4237_, lean_object* v_val_4238_, lean_object* v_k_4239_, lean_object* v_nondep_4240_, lean_object* v_kind_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_){
_start:
{
uint8_t v_nondep_boxed_4250_; uint8_t v_kind_boxed_4251_; uint8_t v___y_73322__boxed_4252_; lean_object* v_res_4253_; 
v_nondep_boxed_4250_ = lean_unbox(v_nondep_4240_);
v_kind_boxed_4251_ = lean_unbox(v_kind_4241_);
v___y_73322__boxed_4252_ = lean_unbox(v___y_4242_);
v_res_4253_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLet_spec__27(v_00_u03b1_4235_, v_name_4236_, v_type_4237_, v_val_4238_, v_k_4239_, v_nondep_boxed_4250_, v_kind_boxed_4251_, v___y_73322__boxed_4252_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_);
lean_dec(v___y_4248_);
lean_dec_ref(v___y_4247_);
lean_dec(v___y_4246_);
lean_dec_ref(v___y_4245_);
lean_dec(v___y_4244_);
lean_dec_ref(v___y_4243_);
return v_res_4253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30(lean_object* v_00_u03b1_4254_, lean_object* v_name_4255_, uint8_t v_bi_4256_, lean_object* v_type_4257_, lean_object* v_k_4258_, uint8_t v_kind_4259_, uint8_t v___y_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_){
_start:
{
lean_object* v___x_4268_; 
v___x_4268_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___redArg(v_name_4255_, v_bi_4256_, v_type_4257_, v_k_4258_, v_kind_4259_, v___y_4260_, v___y_4261_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_);
return v___x_4268_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30___boxed(lean_object* v_00_u03b1_4269_, lean_object* v_name_4270_, lean_object* v_bi_4271_, lean_object* v_type_4272_, lean_object* v_k_4273_, lean_object* v_kind_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_, lean_object* v___y_4280_, lean_object* v___y_4281_, lean_object* v___y_4282_){
_start:
{
uint8_t v_bi_boxed_4283_; uint8_t v_kind_boxed_4284_; uint8_t v___y_73348__boxed_4285_; lean_object* v_res_4286_; 
v_bi_boxed_4283_ = lean_unbox(v_bi_4271_);
v_kind_boxed_4284_ = lean_unbox(v_kind_4274_);
v___y_73348__boxed_4285_ = lean_unbox(v___y_4275_);
v_res_4286_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonLambdaLoop_spec__30(v_00_u03b1_4269_, v_name_4270_, v_bi_boxed_4283_, v_type_4272_, v_k_4273_, v_kind_boxed_4284_, v___y_73348__boxed_4285_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_, v___y_4280_, v___y_4281_);
lean_dec(v___y_4281_);
lean_dec_ref(v___y_4280_);
lean_dec(v___y_4279_);
lean_dec_ref(v___y_4278_);
lean_dec(v___y_4277_);
lean_dec_ref(v___y_4276_);
return v_res_4286_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(lean_object* v_00_u03b2_4287_, lean_object* v_m_4288_, lean_object* v_a_4289_){
_start:
{
lean_object* v___x_4290_; 
v___x_4290_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___redArg(v_m_4288_, v_a_4289_);
return v___x_4290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1___boxed(lean_object* v_00_u03b2_4291_, lean_object* v_m_4292_, lean_object* v_a_4293_){
_start:
{
lean_object* v_res_4294_; 
v_res_4294_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1(v_00_u03b2_4291_, v_m_4292_, v_a_4293_);
lean_dec_ref(v_a_4293_);
lean_dec_ref(v_m_4292_);
return v_res_4294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2(lean_object* v_00_u03b2_4295_, lean_object* v_m_4296_, lean_object* v_a_4297_, lean_object* v_b_4298_){
_start:
{
lean_object* v___x_4299_; 
v___x_4299_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2___redArg(v_m_4296_, v_a_4297_, v_b_4298_);
return v___x_4299_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(lean_object* v_cls_4300_, lean_object* v_msg_4301_, uint8_t v___y_4302_, lean_object* v___y_4303_, lean_object* v___y_4304_, lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_){
_start:
{
lean_object* v___x_4310_; 
v___x_4310_ = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___redArg(v_cls_4300_, v_msg_4301_, v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_);
return v___x_4310_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11___boxed(lean_object* v_cls_4311_, lean_object* v_msg_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_){
_start:
{
uint8_t v___y_73378__boxed_4321_; lean_object* v_res_4322_; 
v___y_73378__boxed_4321_ = lean_unbox(v___y_4313_);
v_res_4322_ = l_Lean_addTrace___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__11(v_cls_4311_, v_msg_4312_, v___y_73378__boxed_4321_, v___y_4314_, v___y_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_);
lean_dec(v___y_4319_);
lean_dec_ref(v___y_4318_);
lean_dec(v___y_4317_);
lean_dec_ref(v___y_4316_);
lean_dec(v___y_4315_);
lean_dec_ref(v___y_4314_);
return v_res_4322_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(lean_object* v_upperBound_4323_, lean_object* v___x_4324_, lean_object* v_f_4325_, lean_object* v___x_4326_, lean_object* v_inst_4327_, lean_object* v_R_4328_, lean_object* v_a_4329_, lean_object* v_b_4330_, lean_object* v_c_4331_, uint8_t v___y_4332_, lean_object* v___y_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_){
_start:
{
lean_object* v___x_4340_; 
v___x_4340_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___redArg(v_upperBound_4323_, v___x_4324_, v_f_4325_, v___x_4326_, v_a_4329_, v_b_4330_, v___y_4332_, v___y_4333_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
return v___x_4340_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_4341_ = _args[0];
lean_object* v___x_4342_ = _args[1];
lean_object* v_f_4343_ = _args[2];
lean_object* v___x_4344_ = _args[3];
lean_object* v_inst_4345_ = _args[4];
lean_object* v_R_4346_ = _args[5];
lean_object* v_a_4347_ = _args[6];
lean_object* v_b_4348_ = _args[7];
lean_object* v_c_4349_ = _args[8];
lean_object* v___y_4350_ = _args[9];
lean_object* v___y_4351_ = _args[10];
lean_object* v___y_4352_ = _args[11];
lean_object* v___y_4353_ = _args[12];
lean_object* v___y_4354_ = _args[13];
lean_object* v___y_4355_ = _args[14];
lean_object* v___y_4356_ = _args[15];
lean_object* v___y_4357_ = _args[16];
_start:
{
uint8_t v___y_73408__boxed_4358_; lean_object* v_res_4359_; 
v___y_73408__boxed_4358_ = lean_unbox(v___y_4350_);
v_res_4359_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_canonAppDefault_spec__12(v_upperBound_4341_, v___x_4342_, v_f_4343_, v___x_4344_, v_inst_4345_, v_R_4346_, v_a_4347_, v_b_4348_, v_c_4349_, v___y_73408__boxed_4358_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_, v___y_4356_);
lean_dec(v___y_4356_);
lean_dec_ref(v___y_4355_);
lean_dec(v___y_4354_);
lean_dec_ref(v___y_4353_);
lean_dec(v___y_4352_);
lean_dec_ref(v___y_4351_);
lean_dec_ref(v___x_4344_);
lean_dec_ref(v_f_4343_);
lean_dec(v___x_4342_);
lean_dec(v_upperBound_4341_);
return v_res_4359_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(lean_object* v_00_u03b2_4360_, lean_object* v_a_4361_, lean_object* v_x_4362_){
_start:
{
lean_object* v___x_4363_; 
v___x_4363_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___redArg(v_a_4361_, v_x_4362_);
return v___x_4363_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11___boxed(lean_object* v_00_u03b2_4364_, lean_object* v_a_4365_, lean_object* v_x_4366_){
_start:
{
lean_object* v_res_4367_; 
v_res_4367_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__1_spec__11(v_00_u03b2_4364_, v_a_4365_, v_x_4366_);
lean_dec(v_x_4366_);
lean_dec_ref(v_a_4365_);
return v_res_4367_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(lean_object* v_00_u03b2_4368_, lean_object* v_a_4369_, lean_object* v_x_4370_){
_start:
{
uint8_t v___x_4371_; 
v___x_4371_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___redArg(v_a_4369_, v_x_4370_);
return v___x_4371_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13___boxed(lean_object* v_00_u03b2_4372_, lean_object* v_a_4373_, lean_object* v_x_4374_){
_start:
{
uint8_t v_res_4375_; lean_object* v_r_4376_; 
v_res_4375_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__13(v_00_u03b2_4372_, v_a_4373_, v_x_4374_);
lean_dec(v_x_4374_);
lean_dec_ref(v_a_4373_);
v_r_4376_ = lean_box(v_res_4375_);
return v_r_4376_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14(lean_object* v_00_u03b2_4377_, lean_object* v_data_4378_){
_start:
{
lean_object* v___x_4379_; 
v___x_4379_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14___redArg(v_data_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15(lean_object* v_00_u03b2_4380_, lean_object* v_a_4381_, lean_object* v_b_4382_, lean_object* v_x_4383_){
_start:
{
lean_object* v___x_4384_; 
v___x_4384_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__15___redArg(v_a_4381_, v_b_4382_, v_x_4383_);
return v___x_4384_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31(lean_object* v_00_u03b2_4385_, lean_object* v_i_4386_, lean_object* v_source_4387_, lean_object* v_target_4388_){
_start:
{
lean_object* v___x_4389_; 
v___x_4389_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31___redArg(v_i_4386_, v_source_4387_, v_target_4388_);
return v___x_4389_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36(lean_object* v_00_u03b2_4390_, lean_object* v_x_4391_, lean_object* v_x_4392_){
_start:
{
lean_object* v___x_4393_; 
v___x_4393_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon_spec__2_spec__14_spec__31_spec__36___redArg(v_x_4391_, v_x_4392_);
return v___x_4393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport(lean_object* v_pinfos_4394_, lean_object* v_i_4395_, lean_object* v_arg_4396_, lean_object* v_a_4397_, lean_object* v_a_4398_, lean_object* v_a_4399_, lean_object* v_a_4400_){
_start:
{
lean_object* v___x_4402_; 
v___x_4402_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_shouldCanon(v_pinfos_4394_, v_i_4395_, v_arg_4396_, v_a_4397_, v_a_4398_, v_a_4399_, v_a_4400_);
if (lean_obj_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4405_; uint8_t v_isShared_4406_; uint8_t v_isSharedCheck_4418_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4418_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4418_ == 0)
{
v___x_4405_ = v___x_4402_;
v_isShared_4406_ = v_isSharedCheck_4418_;
goto v_resetjp_4404_;
}
else
{
lean_inc(v_a_4403_);
lean_dec(v___x_4402_);
v___x_4405_ = lean_box(0);
v_isShared_4406_ = v_isSharedCheck_4418_;
goto v_resetjp_4404_;
}
v_resetjp_4404_:
{
uint8_t v___x_4407_; 
v___x_4407_ = lean_unbox(v_a_4403_);
lean_dec(v_a_4403_);
if (v___x_4407_ == 3)
{
uint8_t v___x_4408_; lean_object* v___x_4409_; lean_object* v___x_4411_; 
v___x_4408_ = 0;
v___x_4409_ = lean_box(v___x_4408_);
if (v_isShared_4406_ == 0)
{
lean_ctor_set(v___x_4405_, 0, v___x_4409_);
v___x_4411_ = v___x_4405_;
goto v_reusejp_4410_;
}
else
{
lean_object* v_reuseFailAlloc_4412_; 
v_reuseFailAlloc_4412_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4412_, 0, v___x_4409_);
v___x_4411_ = v_reuseFailAlloc_4412_;
goto v_reusejp_4410_;
}
v_reusejp_4410_:
{
return v___x_4411_;
}
}
else
{
uint8_t v___x_4413_; lean_object* v___x_4414_; lean_object* v___x_4416_; 
v___x_4413_ = 1;
v___x_4414_ = lean_box(v___x_4413_);
if (v_isShared_4406_ == 0)
{
lean_ctor_set(v___x_4405_, 0, v___x_4414_);
v___x_4416_ = v___x_4405_;
goto v_reusejp_4415_;
}
else
{
lean_object* v_reuseFailAlloc_4417_; 
v_reuseFailAlloc_4417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4417_, 0, v___x_4414_);
v___x_4416_ = v_reuseFailAlloc_4417_;
goto v_reusejp_4415_;
}
v_reusejp_4415_:
{
return v___x_4416_;
}
}
}
}
else
{
lean_object* v_a_4419_; lean_object* v___x_4421_; uint8_t v_isShared_4422_; uint8_t v_isSharedCheck_4426_; 
v_a_4419_ = lean_ctor_get(v___x_4402_, 0);
v_isSharedCheck_4426_ = !lean_is_exclusive(v___x_4402_);
if (v_isSharedCheck_4426_ == 0)
{
v___x_4421_ = v___x_4402_;
v_isShared_4422_ = v_isSharedCheck_4426_;
goto v_resetjp_4420_;
}
else
{
lean_inc(v_a_4419_);
lean_dec(v___x_4402_);
v___x_4421_ = lean_box(0);
v_isShared_4422_ = v_isSharedCheck_4426_;
goto v_resetjp_4420_;
}
v_resetjp_4420_:
{
lean_object* v___x_4424_; 
if (v_isShared_4422_ == 0)
{
v___x_4424_ = v___x_4421_;
goto v_reusejp_4423_;
}
else
{
lean_object* v_reuseFailAlloc_4425_; 
v_reuseFailAlloc_4425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4425_, 0, v_a_4419_);
v___x_4424_ = v_reuseFailAlloc_4425_;
goto v_reusejp_4423_;
}
v_reusejp_4423_:
{
return v___x_4424_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Canon_isSupport___boxed(lean_object* v_pinfos_4427_, lean_object* v_i_4428_, lean_object* v_arg_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_, lean_object* v_a_4432_, lean_object* v_a_4433_, lean_object* v_a_4434_){
_start:
{
lean_object* v_res_4435_; 
v_res_4435_ = l_Lean_Meta_Sym_Canon_isSupport(v_pinfos_4427_, v_i_4428_, v_arg_4429_, v_a_4430_, v_a_4431_, v_a_4432_, v_a_4433_);
lean_dec(v_a_4433_);
lean_dec_ref(v_a_4432_);
lean_dec(v_a_4431_);
lean_dec_ref(v_a_4430_);
lean_dec(v_i_4428_);
lean_dec_ref(v_pinfos_4427_);
return v_res_4435_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(lean_object* v_category_4436_, lean_object* v_opts_4437_, lean_object* v_act_4438_, lean_object* v_decl_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_){
_start:
{
lean_object* v___x_4447_; lean_object* v___x_4448_; 
lean_inc(v___y_4445_);
lean_inc_ref(v___y_4444_);
lean_inc(v___y_4443_);
lean_inc_ref(v___y_4442_);
lean_inc(v___y_4441_);
lean_inc_ref(v___y_4440_);
v___x_4447_ = lean_apply_6(v_act_4438_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_);
v___x_4448_ = l_Lean_profileitIOUnsafe___redArg(v_category_4436_, v_opts_4437_, v___x_4447_, v_decl_4439_);
return v___x_4448_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg___boxed(lean_object* v_category_4449_, lean_object* v_opts_4450_, lean_object* v_act_4451_, lean_object* v_decl_4452_, lean_object* v___y_4453_, lean_object* v___y_4454_, lean_object* v___y_4455_, lean_object* v___y_4456_, lean_object* v___y_4457_, lean_object* v___y_4458_, lean_object* v___y_4459_){
_start:
{
lean_object* v_res_4460_; 
v_res_4460_ = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v_category_4449_, v_opts_4450_, v_act_4451_, v_decl_4452_, v___y_4453_, v___y_4454_, v___y_4455_, v___y_4456_, v___y_4457_, v___y_4458_);
lean_dec(v___y_4458_);
lean_dec_ref(v___y_4457_);
lean_dec(v___y_4456_);
lean_dec_ref(v___y_4455_);
lean_dec(v___y_4454_);
lean_dec_ref(v___y_4453_);
lean_dec_ref(v_opts_4450_);
lean_dec_ref(v_category_4449_);
return v_res_4460_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(lean_object* v_00_u03b1_4461_, lean_object* v_category_4462_, lean_object* v_opts_4463_, lean_object* v_act_4464_, lean_object* v_decl_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_, lean_object* v___y_4470_, lean_object* v___y_4471_){
_start:
{
lean_object* v___x_4473_; 
v___x_4473_ = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v_category_4462_, v_opts_4463_, v_act_4464_, v_decl_4465_, v___y_4466_, v___y_4467_, v___y_4468_, v___y_4469_, v___y_4470_, v___y_4471_);
return v___x_4473_;
}
}
LEAN_EXPORT lean_object* l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___boxed(lean_object* v_00_u03b1_4474_, lean_object* v_category_4475_, lean_object* v_opts_4476_, lean_object* v_act_4477_, lean_object* v_decl_4478_, lean_object* v___y_4479_, lean_object* v___y_4480_, lean_object* v___y_4481_, lean_object* v___y_4482_, lean_object* v___y_4483_, lean_object* v___y_4484_, lean_object* v___y_4485_){
_start:
{
lean_object* v_res_4486_; 
v_res_4486_ = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0(v_00_u03b1_4474_, v_category_4475_, v_opts_4476_, v_act_4477_, v_decl_4478_, v___y_4479_, v___y_4480_, v___y_4481_, v___y_4482_, v___y_4483_, v___y_4484_);
lean_dec(v___y_4484_);
lean_dec_ref(v___y_4483_);
lean_dec(v___y_4482_);
lean_dec_ref(v___y_4481_);
lean_dec(v___y_4480_);
lean_dec_ref(v___y_4479_);
lean_dec_ref(v_opts_4476_);
lean_dec_ref(v_category_4475_);
return v_res_4486_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0(uint8_t v___x_4487_, lean_object* v_e_4488_, uint8_t v___x_4489_, lean_object* v___y_4490_, lean_object* v___y_4491_, lean_object* v___y_4492_, lean_object* v___y_4493_, lean_object* v___y_4494_, lean_object* v___y_4495_){
_start:
{
lean_object* v___y_4498_; lean_object* v___x_4507_; uint8_t v_transparency_4508_; uint8_t v___x_4509_; 
v___x_4507_ = l_Lean_Meta_Context_config(v___y_4492_);
v_transparency_4508_ = lean_ctor_get_uint8(v___x_4507_, 9);
lean_dec_ref(v___x_4507_);
v___x_4509_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4508_, v___x_4487_);
if (v___x_4509_ == 0)
{
lean_object* v_keyedConfig_4510_; uint8_t v_trackZetaDelta_4511_; lean_object* v_zetaDeltaSet_4512_; lean_object* v_lctx_4513_; lean_object* v_localInstances_4514_; lean_object* v_defEqCtx_x3f_4515_; lean_object* v_synthPendingDepth_4516_; lean_object* v_customCanUnfoldPredicate_x3f_4517_; uint8_t v_univApprox_4518_; uint8_t v_inTypeClassResolution_4519_; uint8_t v_cacheInferType_4520_; lean_object* v___x_4521_; lean_object* v___x_4522_; lean_object* v___x_4523_; 
v_keyedConfig_4510_ = lean_ctor_get(v___y_4492_, 0);
v_trackZetaDelta_4511_ = lean_ctor_get_uint8(v___y_4492_, sizeof(void*)*7);
v_zetaDeltaSet_4512_ = lean_ctor_get(v___y_4492_, 1);
v_lctx_4513_ = lean_ctor_get(v___y_4492_, 2);
v_localInstances_4514_ = lean_ctor_get(v___y_4492_, 3);
v_defEqCtx_x3f_4515_ = lean_ctor_get(v___y_4492_, 4);
v_synthPendingDepth_4516_ = lean_ctor_get(v___y_4492_, 5);
v_customCanUnfoldPredicate_x3f_4517_ = lean_ctor_get(v___y_4492_, 6);
v_univApprox_4518_ = lean_ctor_get_uint8(v___y_4492_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4519_ = lean_ctor_get_uint8(v___y_4492_, sizeof(void*)*7 + 2);
v_cacheInferType_4520_ = lean_ctor_get_uint8(v___y_4492_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4510_);
v___x_4521_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4487_, v_keyedConfig_4510_);
lean_inc(v_customCanUnfoldPredicate_x3f_4517_);
lean_inc(v_synthPendingDepth_4516_);
lean_inc(v_defEqCtx_x3f_4515_);
lean_inc_ref(v_localInstances_4514_);
lean_inc_ref(v_lctx_4513_);
lean_inc(v_zetaDeltaSet_4512_);
v___x_4522_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4522_, 0, v___x_4521_);
lean_ctor_set(v___x_4522_, 1, v_zetaDeltaSet_4512_);
lean_ctor_set(v___x_4522_, 2, v_lctx_4513_);
lean_ctor_set(v___x_4522_, 3, v_localInstances_4514_);
lean_ctor_set(v___x_4522_, 4, v_defEqCtx_x3f_4515_);
lean_ctor_set(v___x_4522_, 5, v_synthPendingDepth_4516_);
lean_ctor_set(v___x_4522_, 6, v_customCanUnfoldPredicate_x3f_4517_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7, v_trackZetaDelta_4511_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 1, v_univApprox_4518_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4519_);
lean_ctor_set_uint8(v___x_4522_, sizeof(void*)*7 + 3, v_cacheInferType_4520_);
v___x_4523_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_4488_, v___x_4489_, v___y_4490_, v___y_4491_, v___x_4522_, v___y_4493_, v___y_4494_, v___y_4495_);
lean_dec_ref_known(v___x_4522_, 7);
v___y_4498_ = v___x_4523_;
goto v___jp_4497_;
}
else
{
lean_object* v___x_4524_; 
v___x_4524_ = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_canon(v_e_4488_, v___x_4489_, v___y_4490_, v___y_4491_, v___y_4492_, v___y_4493_, v___y_4494_, v___y_4495_);
v___y_4498_ = v___x_4524_;
goto v___jp_4497_;
}
v___jp_4497_:
{
if (lean_obj_tag(v___y_4498_) == 0)
{
return v___y_4498_;
}
else
{
lean_object* v_a_4499_; lean_object* v___x_4501_; uint8_t v_isShared_4502_; uint8_t v_isSharedCheck_4506_; 
v_a_4499_ = lean_ctor_get(v___y_4498_, 0);
v_isSharedCheck_4506_ = !lean_is_exclusive(v___y_4498_);
if (v_isSharedCheck_4506_ == 0)
{
v___x_4501_ = v___y_4498_;
v_isShared_4502_ = v_isSharedCheck_4506_;
goto v_resetjp_4500_;
}
else
{
lean_inc(v_a_4499_);
lean_dec(v___y_4498_);
v___x_4501_ = lean_box(0);
v_isShared_4502_ = v_isSharedCheck_4506_;
goto v_resetjp_4500_;
}
v_resetjp_4500_:
{
lean_object* v___x_4504_; 
if (v_isShared_4502_ == 0)
{
v___x_4504_ = v___x_4501_;
goto v_reusejp_4503_;
}
else
{
lean_object* v_reuseFailAlloc_4505_; 
v_reuseFailAlloc_4505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4505_, 0, v_a_4499_);
v___x_4504_ = v_reuseFailAlloc_4505_;
goto v_reusejp_4503_;
}
v_reusejp_4503_:
{
return v___x_4504_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___lam__0___boxed(lean_object* v___x_4525_, lean_object* v_e_4526_, lean_object* v___x_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_){
_start:
{
uint8_t v___x_2117__boxed_4535_; uint8_t v___x_2118__boxed_4536_; lean_object* v_res_4537_; 
v___x_2117__boxed_4535_ = lean_unbox(v___x_4525_);
v___x_2118__boxed_4536_ = lean_unbox(v___x_4527_);
v_res_4537_ = l_Lean_Meta_Sym_canon___lam__0(v___x_2117__boxed_4535_, v_e_4526_, v___x_2118__boxed_4536_, v___y_4528_, v___y_4529_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_);
lean_dec(v___y_4533_);
lean_dec_ref(v___y_4532_);
lean_dec(v___y_4531_);
lean_dec_ref(v___y_4530_);
lean_dec(v___y_4529_);
lean_dec_ref(v___y_4528_);
return v_res_4537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon(lean_object* v_e_4539_, lean_object* v_a_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; uint8_t v___x_4549_; uint8_t v___x_4550_; lean_object* v___x_4551_; lean_object* v___x_4552_; lean_object* v___f_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; 
v___x_4547_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_4544_);
v___x_4548_ = ((lean_object*)(l_Lean_Meta_Sym_canon___closed__0));
v___x_4549_ = 0;
v___x_4550_ = 2;
v___x_4551_ = lean_box(v___x_4550_);
v___x_4552_ = lean_box(v___x_4549_);
v___f_4553_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_canon___lam__0___boxed), 10, 3);
lean_closure_set(v___f_4553_, 0, v___x_4551_);
lean_closure_set(v___f_4553_, 1, v_e_4539_);
lean_closure_set(v___f_4553_, 2, v___x_4552_);
v___x_4554_ = lean_box(0);
v___x_4555_ = l_Lean_profileitM___at___00Lean_Meta_Sym_canon_spec__0___redArg(v___x_4548_, v___x_4547_, v___f_4553_, v___x_4554_, v_a_4540_, v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_);
lean_dec_ref(v___x_4547_);
return v___x_4555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_canon___boxed(lean_object* v_e_4556_, lean_object* v_a_4557_, lean_object* v_a_4558_, lean_object* v_a_4559_, lean_object* v_a_4560_, lean_object* v_a_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_){
_start:
{
lean_object* v_res_4564_; 
v_res_4564_ = l_Lean_Meta_Sym_canon(v_e_4556_, v_a_4557_, v_a_4558_, v_a_4559_, v_a_4560_, v_a_4561_, v_a_4562_);
lean_dec(v_a_4562_);
lean_dec_ref(v_a_4561_);
lean_dec(v_a_4560_);
lean_dec_ref(v_a_4559_);
lean_dec(v_a_4558_);
lean_dec_ref(v_a_4557_);
return v_res_4564_;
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
res = l___private_Lean_Meta_Sym_Canon_0__Lean_Meta_Sym_Canon_initFn_00___x40_Lean_Meta_Sym_Canon_1925315962____hygCtx___hyg_2_();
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
