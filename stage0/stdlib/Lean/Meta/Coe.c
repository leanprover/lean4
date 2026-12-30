// Lean compiler output
// Module: Lean.Meta.Coe
// Imports: public import Lean.Meta.AppBuilder import Lean.ExtraModUses import Lean.Meta.WHNF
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
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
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
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
struct lean_results_1 l_Lean_registerTagAttribute(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
uint8_t l_Lean_TagAttribute_hasTag(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArgD(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_decLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isLevelDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isMonad_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppOptM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
uint8_t l_Lean_Expr_isSort(lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "coe_decl"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(225, 217, 140, 88, 250, 134, 204, 64)}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "auxiliary definition used to implement coercion (unfolded during elaboration)"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "coeDeclAttr"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(110, 20, 115, 115, 128, 118, 26, 153)}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coeDeclAttr;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 307, .m_capacity = 307, .m_length = 306, .m_data = "Tags declarations to be unfolded during coercion elaboration.\n\nThis is mostly used to hide coercion implementation details and show the coerced result instead of\nan application of auxiliary definitions (e.g. `CoeT.coe`, `Coe.coe`). This attribute only works on\nreducible functions and instance projections."};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(13) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(22) << 1) | 1)),((lean_object*)(((size_t)(112) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__1_value),((lean_object*)(((size_t)(112) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(21) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(21) << 1) | 1)),((lean_object*)(((size_t)(30) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__4_value),((lean_object*)(((size_t)(30) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_isCoeDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isCoeDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__12_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__13_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__19_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__19_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__20_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__22 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__22_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__24 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__24_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__26 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__26_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__27 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__27_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__28 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__28_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__29 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__29_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_expandCoe___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_expandCoe___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__0_value;
static const lean_string_object l_Lean_Meta_expandCoe___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Coe"};
static const lean_object* l_Lean_Meta_expandCoe___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_expandCoe___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "coe"};
static const lean_object* l_Lean_Meta_expandCoe___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__2_value;
static const lean_ctor_object l_Lean_Meta_expandCoe___lam__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(215, 70, 184, 182, 52, 50, 221, 222)}};
static const lean_ctor_object l_Lean_Meta_expandCoe___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 161, 101, 251, 53, 131, 233)}};
static const lean_object* l_Lean_Meta_expandCoe___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__3_value;
static const lean_array_object l_Lean_Meta_expandCoe___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_expandCoe___lam__1___closed__4 = (const lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1;
static lean_once_cell_t l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_expandCoe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_expandCoe___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_expandCoe___closed__0 = (const lean_object*)&l_Lean_Meta_expandCoe___closed__0_value;
static const lean_closure_object l_Lean_Meta_expandCoe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_expandCoe___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_expandCoe___closed__1 = (const lean_object*)&l_Lean_Meta_expandCoe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "autoLift"};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(168, 70, 99, 132, 14, 255, 243, 87)}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "Insert monadic lifts (i.e., `liftM` and coercions) when needed."};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(197, 184, 93, 140, 214, 99, 153, 189)}};
static const lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_autoLift;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "CoeT"};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 0, 82, 253, 29, 221, 45, 84)}};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 0, 82, 253, 29, 221, 45, 84)}};
static const lean_ctor_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(21, 80, 89, 153, 124, 3, 255, 77)}};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Could not coerce"};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__3_value;
static lean_once_cell_t l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4;
static const lean_string_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "\nto"};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6;
static const lean_string_object l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "\ncoerced expression has wrong type:"};
static const lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceSimpleRecordingNames_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceSimple_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceSimple_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_coerceToFunction_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "CoeFun"};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_coerceToFunction_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 121, 249, 91, 203, 193, 161, 225)}};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_coerceToFunction_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(224, 121, 249, 91, 203, 193, 161, 225)}};
static const lean_ctor_object l_Lean_Meta_coerceToFunction_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(69, 94, 101, 78, 118, 25, 69, 111)}};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_coerceToFunction_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Failed to coerce"};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__3_value;
static lean_once_cell_t l_Lean_Meta_coerceToFunction_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__4;
static const lean_string_object l_Lean_Meta_coerceToFunction_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "\nto a function: After applying `CoeFun.coe`, result is still not a function"};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Meta_coerceToFunction_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__6;
static const lean_string_object l_Lean_Meta_coerceToFunction_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "This is often due to incorrect `CoeFun` instances; the synthesized instance was"};
static const lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_coerceToFunction_x3f___closed__7_value;
static lean_once_cell_t l_Lean_Meta_coerceToFunction_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceToFunction_x3f___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceToFunction_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceToFunction_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_coerceToSort_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "CoeSort"};
static const lean_object* l_Lean_Meta_coerceToSort_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_coerceToSort_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 41, 56, 145, 201, 10, 66, 222)}};
static const lean_object* l_Lean_Meta_coerceToSort_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_coerceToSort_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 41, 56, 145, 201, 10, 66, 222)}};
static const lean_ctor_object l_Lean_Meta_coerceToSort_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_expandCoe___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(249, 65, 70, 162, 243, 253, 64, 246)}};
static const lean_object* l_Lean_Meta_coerceToSort_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_coerceToSort_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "\nto a type: After applying `CoeSort.coe`, result is still not a type"};
static const lean_object* l_Lean_Meta_coerceToSort_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__3_value;
static lean_once_cell_t l_Lean_Meta_coerceToSort_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceToSort_x3f___closed__4;
static const lean_string_object l_Lean_Meta_coerceToSort_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "This is often due to incorrect `CoeSort` instances; the synthesized instance was"};
static const lean_object* l_Lean_Meta_coerceToSort_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_coerceToSort_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Meta_coerceToSort_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceToSort_x3f___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceToSort_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceToSort_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isTypeApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMonadApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMonadApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceMonadLift_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceMonadLift_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "MonadLiftT"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(236, 247, 249, 204, 219, 215, 23, 105)}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "liftM"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(102, 61, 106, 101, 51, 7, 16, 91)}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__3_value;
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__4_value;
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__5_value;
static lean_once_cell_t l_Lean_Meta_coerceMonadLift_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__6;
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__7_value;
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "liftCoeM"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__8_value;
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__9_value_aux_0),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(71, 59, 146, 186, 152, 132, 76, 197)}};
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__9_value_aux_1),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(59, 34, 101, 209, 97, 81, 138, 47)}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__9_value;
static const lean_string_object l_Lean_Meta_coerceMonadLift_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "coeM"};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__10_value;
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(71, 59, 146, 186, 152, 132, 76, 197)}};
static const lean_ctor_object l_Lean_Meta_coerceMonadLift_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__10_value),LEAN_SCALAR_PTR_LITERAL(21, 111, 129, 2, 187, 243, 141, 114)}};
static const lean_object* l_Lean_Meta_coerceMonadLift_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_coerceMonadLift_x3f___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceMonadLift_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceMonadLift_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceCollectingNames_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerceCollectingNames_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerce_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_coerce_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_(lean_object* v_x_1_, lean_object* v___y_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_box(0);
v_tag_6_ = 0;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed(lean_object* v_x_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_){
_start:
{
lean_object* v_res_11_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___lam__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_(v_x_7_, v___y_8_, v___y_9_);
v_res_11_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_11_, 0, _res.v0);
}
lean_dec(v___y_9_);
lean_dec_ref(v___y_8_);
lean_dec(v_x_7_);
return v_res_11_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; lean_object* v___x_30_; uint8_t v___x_31_; 
v___f_25_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_26_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_27_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_28_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_29_ = 0;
v___x_30_ = lean_box(2);
v___x_31_ = 0;
return l_Lean_registerTagAttribute(v___x_26_, v___x_27_, v___f_25_, v___x_28_, v___x_29_, v___x_30_, v___x_31_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed(lean_object* v_a_34_){
_start:
{
lean_object* v_res_35_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_();
v_res_35_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_35_, 0, _res.v0);
}
return v_res_35_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1(){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; 
v___x_38_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_39_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_38_, v___x_39_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___boxed(lean_object* v_a_42_){
_start:
{
lean_object* v_res_43_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1();
v_res_43_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_43_, 0, _res.v0);
}
return v_res_43_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3(){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; 
v___x_70_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2_));
v___x_71_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_70_, v___x_71_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___boxed(lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3();
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
return v_res_75_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_isCoeDecl(lean_object* v_env_76_, lean_object* v_declName_77_){
_start:
{
lean_object* v___x_78_; uint8_t v___x_79_; 
v___x_78_ = l_Lean_Meta_coeDeclAttr;
v___x_79_ = l_Lean_TagAttribute_hasTag(v___x_78_, v_env_76_, v_declName_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isCoeDecl___boxed(lean_object* v_env_80_, lean_object* v_declName_81_){
_start:
{
uint8_t v_res_82_; lean_object* v_r_83_; 
v_res_82_ = l_Lean_Meta_isCoeDecl(v_env_80_, v_declName_81_);
lean_dec_ref(v_env_80_);
v_r_83_ = lean_box(v_res_82_);
return v_r_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg(lean_object* v_declName_84_, lean_object* v___y_85_){
_start:
{
lean_object* v___x_87_; lean_object* v_env_88_; lean_object* v___x_89_; uint8_t v_tag_90_; 
v___x_87_ = lean_st_ref_get(v___y_85_);
v_env_88_ = lean_ctor_get(v___x_87_, 0);
lean_inc_ref(v_env_88_);
lean_dec(v___x_87_);
v___x_89_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_88_, v_declName_84_);
lean_dec_ref(v_env_88_);
v_tag_90_ = 0;
struct lean_results_1 _res = {v___x_89_, v_tag_90_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg___boxed(lean_object* v_declName_91_, lean_object* v___y_92_, lean_object* v___y_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg(v_declName_91_, v___y_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_92_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0(lean_object* v_declName_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg(v_declName_95_, v___y_99_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___boxed(lean_object* v_declName_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v_res_109_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0(v_declName_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v_res_109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_109_, 0, _res.v0);
}
lean_dec(v___y_107_);
lean_dec_ref(v___y_106_);
lean_dec(v___y_105_);
lean_dec_ref(v___y_104_);
return v_res_109_;
}
}
static lean_object* _init_l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = lean_box(0);
v___x_111_ = l_Lean_Expr_sort___override(v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget(lean_object* v_e_112_, lean_object* v_nm_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_){
_start:
{
lean_object* v___y_119_; uint8_t v___y_120_; 
lean_inc(v_nm_113_);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00__private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget_spec__0___redArg(v_nm_113_, v_a_117_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
if (lean_obj_tag(v___y_119_) == 1)
{
lean_object* v_val_121_; lean_object* v_numParams_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v_val_121_ = lean_ctor_get(v___y_119_, 0);
lean_inc(v_val_121_);
lean_dec_ref_known(v___y_119_, 1);
v_numParams_122_ = lean_ctor_get(v_val_121_, 1);
lean_inc(v_numParams_122_);
lean_dec(v_val_121_);
v___x_123_ = lean_obj_once(&l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0, &l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0_once, _init_l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___closed__0);
v___x_124_ = l_Lean_Expr_getAppNumArgs(v_e_112_);
v___x_125_ = lean_nat_sub(v___x_124_, v_numParams_122_);
lean_dec(v_numParams_122_);
lean_dec(v___x_124_);
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_nat_sub(v___x_125_, v___x_126_);
lean_dec(v___x_125_);
v___x_128_ = l_Lean_Expr_getRevArgD(v_e_112_, v___x_127_, v___x_123_);
lean_dec_ref(v_e_112_);
v___x_129_ = l_Lean_Expr_getAppFn(v___x_128_);
v___x_130_ = l_Lean_Expr_isConst(v___x_129_);
if (v___x_130_ == 0)
{
uint8_t v_tag_131_; 
lean_dec_ref(v___x_129_);
lean_dec_ref(v___x_128_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v_nm_113_, v_tag_131_};
return _res;
}
else
{
lean_object* v___x_132_; 
lean_dec(v_nm_113_);
v___x_132_ = l_Lean_Expr_constName_x21(v___x_129_);
lean_dec_ref(v___x_129_);
v_e_112_ = v___x_128_;
v_nm_113_ = v___x_132_;
goto _start;
}
}
else
{
uint8_t v_tag_135_; 
lean_dec(v___y_119_);
lean_dec_ref(v_e_112_);
v_tag_135_ = 0;
struct lean_results_1 _res = {v_nm_113_, v_tag_135_};
return _res;
}
}
else
{
uint8_t v_tag_136_; 
lean_dec(v_nm_113_);
lean_dec_ref(v_e_112_);
v_tag_136_ = 1;
struct lean_results_1 _res = {v___y_119_, v_tag_136_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget___boxed(lean_object* v_e_137_, lean_object* v_nm_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget(v_e_137_, v_nm_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
return v_res_144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe___lam__0(lean_object* v_e_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_){
_start:
{
lean_object* v___x_152_; lean_object* v___x_153_; uint8_t v_tag_154_; 
v___x_152_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_152_, 0, v_e_145_);
v___x_153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_153_, 0, v___x_152_);
lean_ctor_set(v___x_153_, 1, v___y_146_);
v_tag_154_ = 0;
struct lean_results_1 _res = {v___x_153_, v_tag_154_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___lam__0___boxed(lean_object* v_e_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe___lam__0(v_e_155_, v___y_156_, v___y_157_, v___y_158_, v___y_159_, v___y_160_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v___y_160_);
lean_dec_ref(v___y_159_);
lean_dec(v___y_158_);
lean_dec_ref(v___y_157_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___lam__0(lean_object* v_addEntryFn_163_, lean_object* v_entry_164_, lean_object* v_s_165_){
_start:
{
lean_object* v_importedEntries_166_; lean_object* v_state_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_175_; 
v_importedEntries_166_ = lean_ctor_get(v_s_165_, 0);
v_state_167_ = lean_ctor_get(v_s_165_, 1);
v_isSharedCheck_175_ = !lean_is_exclusive(v_s_165_);
if (v_isSharedCheck_175_ == 0)
{
v___x_169_ = v_s_165_;
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_state_167_);
lean_inc(v_importedEntries_166_);
lean_dec(v_s_165_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v_state_171_; lean_object* v___x_173_; 
v_state_171_ = lean_apply_2(v_addEntryFn_163_, v_state_167_, v_entry_164_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 1, v_state_171_);
v___x_173_ = v___x_169_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_importedEntries_166_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_state_171_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_176_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0);
v___x_178_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_178_, 0, v___x_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg(){
_start:
{
lean_object* v___x_180_; 
v___x_180_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__1);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v___dummy_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg();
return v_res_182_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0);
v___x_184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_184_, 0, v___x_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg(){
_start:
{
lean_object* v___x_186_; 
v___x_186_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___closed__0);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg___boxed(lean_object* v___dummy_187_){
_start:
{
lean_object* v_res_188_; 
v_res_188_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg();
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8(lean_object* v_msgData_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v___x_195_; lean_object* v_env_196_; uint8_t v___x_197_; lean_object* v_env_198_; lean_object* v___x_199_; lean_object* v_toCold_200_; lean_object* v_mctx_201_; lean_object* v_lctx_202_; lean_object* v_options_203_; lean_object* v___x_204_; lean_object* v___x_205_; uint8_t v_tag_206_; 
v___x_195_ = lean_st_ref_get(v___y_193_);
v_env_196_ = lean_ctor_get(v___x_195_, 0);
lean_inc_ref(v_env_196_);
lean_dec(v___x_195_);
v___x_197_ = 0;
v_env_198_ = l_Lean_Environment_setRecordingDeps(v_env_196_, v___x_197_);
v___x_199_ = lean_st_ref_get(v___y_191_);
v_toCold_200_ = lean_ctor_get(v___y_192_, 0);
v_mctx_201_ = lean_ctor_get(v___x_199_, 0);
lean_inc_ref(v_mctx_201_);
lean_dec(v___x_199_);
v_lctx_202_ = lean_ctor_get(v___y_190_, 2);
v_options_203_ = lean_ctor_get(v_toCold_200_, 2);
lean_inc_ref(v_options_203_);
lean_inc_ref(v_lctx_202_);
v___x_204_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_204_, 0, v_env_198_);
lean_ctor_set(v___x_204_, 1, v_mctx_201_);
lean_ctor_set(v___x_204_, 2, v_lctx_202_);
lean_ctor_set(v___x_204_, 3, v_options_203_);
v___x_205_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_204_);
lean_ctor_set(v___x_205_, 1, v_msgData_189_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v___x_205_, v_tag_206_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8___boxed(lean_object* v_msgData_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_){
_start:
{
lean_object* v_res_213_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8(v_msgData_207_, v___y_208_, v___y_209_, v___y_210_, v___y_211_);
v_res_213_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_213_, 0, _res.v0);
}
lean_dec(v___y_211_);
lean_dec_ref(v___y_210_);
lean_dec(v___y_209_);
lean_dec_ref(v___y_208_);
return v_res_213_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4(lean_object* v_cls_217_, lean_object* v_msg_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_ref_225_; lean_object* v___y_226_; uint8_t v___y_227_; lean_object* v___x_228_; lean_object* v_traceState_229_; lean_object* v_env_230_; lean_object* v_nextMacroScope_231_; lean_object* v_ngen_232_; lean_object* v_auxDeclNGen_233_; lean_object* v_cache_234_; lean_object* v_recordedDeps_235_; lean_object* v_messages_236_; lean_object* v_infoState_237_; lean_object* v_snapshotTasks_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_267_; 
v_ref_225_ = lean_ctor_get(v___y_222_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8(v_msg_218_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
v___x_228_ = lean_st_ref_take(v___y_223_);
v_traceState_229_ = lean_ctor_get(v___x_228_, 4);
v_env_230_ = lean_ctor_get(v___x_228_, 0);
v_nextMacroScope_231_ = lean_ctor_get(v___x_228_, 1);
v_ngen_232_ = lean_ctor_get(v___x_228_, 2);
v_auxDeclNGen_233_ = lean_ctor_get(v___x_228_, 3);
v_cache_234_ = lean_ctor_get(v___x_228_, 5);
v_recordedDeps_235_ = lean_ctor_get(v___x_228_, 6);
v_messages_236_ = lean_ctor_get(v___x_228_, 7);
v_infoState_237_ = lean_ctor_get(v___x_228_, 8);
v_snapshotTasks_238_ = lean_ctor_get(v___x_228_, 9);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_267_ == 0)
{
v___x_240_ = v___x_228_;
v_isShared_241_ = v_isSharedCheck_267_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_snapshotTasks_238_);
lean_inc(v_infoState_237_);
lean_inc(v_messages_236_);
lean_inc(v_recordedDeps_235_);
lean_inc(v_cache_234_);
lean_inc(v_traceState_229_);
lean_inc(v_auxDeclNGen_233_);
lean_inc(v_ngen_232_);
lean_inc(v_nextMacroScope_231_);
lean_inc(v_env_230_);
lean_dec(v___x_228_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_267_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
uint64_t v_tid_242_; lean_object* v_traces_243_; lean_object* v___x_245_; uint8_t v_isShared_246_; uint8_t v_isSharedCheck_266_; 
v_tid_242_ = lean_ctor_get_uint64(v_traceState_229_, sizeof(void*)*1);
v_traces_243_ = lean_ctor_get(v_traceState_229_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v_traceState_229_);
if (v_isSharedCheck_266_ == 0)
{
v___x_245_ = v_traceState_229_;
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
else
{
lean_inc(v_traces_243_);
lean_dec(v_traceState_229_);
v___x_245_ = lean_box(0);
v_isShared_246_ = v_isSharedCheck_266_;
goto v_resetjp_244_;
}
v_resetjp_244_:
{
lean_object* v___x_247_; lean_object* v___x_248_; double v___x_249_; uint8_t v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
v___x_247_ = lean_box(0);
v___x_248_ = lean_box(0);
v___x_249_ = lean_float_of_bits(0ULL);
v___x_250_ = 0;
v___x_251_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__0));
v___x_252_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_252_, 0, v_cls_217_);
lean_ctor_set(v___x_252_, 1, v___x_248_);
lean_ctor_set(v___x_252_, 2, v___x_251_);
lean_ctor_set_float(v___x_252_, sizeof(void*)*3, v___x_249_);
lean_ctor_set_float(v___x_252_, sizeof(void*)*3 + 8, v___x_249_);
lean_ctor_set_uint8(v___x_252_, sizeof(void*)*3 + 16, v___x_250_);
v___x_253_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__1));
v___x_254_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_254_, 0, v___x_252_);
lean_ctor_set(v___x_254_, 1, v___y_226_);
lean_ctor_set(v___x_254_, 2, v___x_253_);
lean_inc(v_ref_225_);
v___x_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_255_, 0, v_ref_225_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
v___x_256_ = l_Lean_PersistentArray_push___redArg(v_traces_243_, v___x_255_);
if (v_isShared_246_ == 0)
{
lean_ctor_set(v___x_245_, 0, v___x_256_);
v___x_258_ = v___x_245_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_256_);
lean_ctor_set_uint64(v_reuseFailAlloc_265_, sizeof(void*)*1, v_tid_242_);
v___x_258_ = v_reuseFailAlloc_265_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_260_; 
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 4, v___x_258_);
v___x_260_ = v___x_240_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_env_230_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_nextMacroScope_231_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_ngen_232_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v_auxDeclNGen_233_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v___x_258_);
lean_ctor_set(v_reuseFailAlloc_264_, 5, v_cache_234_);
lean_ctor_set(v_reuseFailAlloc_264_, 6, v_recordedDeps_235_);
lean_ctor_set(v_reuseFailAlloc_264_, 7, v_messages_236_);
lean_ctor_set(v_reuseFailAlloc_264_, 8, v_infoState_237_);
lean_ctor_set(v_reuseFailAlloc_264_, 9, v_snapshotTasks_238_);
v___x_260_ = v_reuseFailAlloc_264_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v_tag_263_; 
v___x_261_ = lean_st_ref_put(v___y_223_, v___x_260_);
v___x_262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_262_, 0, v___x_247_);
lean_ctor_set(v___x_262_, 1, v___y_219_);
v_tag_263_ = 0;
struct lean_results_1 _res = {v___x_262_, v_tag_263_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___boxed(lean_object* v_cls_268_, lean_object* v_msg_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_){
_start:
{
lean_object* v_res_276_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4(v_cls_268_, v_msg_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v___y_274_);
lean_dec_ref(v___y_273_);
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
return v_res_276_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(lean_object* v_keys_277_, lean_object* v_k_278_, uint8_t v_miss_279_, size_t v_i_280_){
_start:
{
size_t v___x_281_; uint8_t v___x_282_; 
v___x_281_ = lean_array_size(v_keys_277_);
v___x_282_ = lean_usize_dec_lt(v_i_280_, v___x_281_);
if (v___x_282_ == 0)
{
return v_miss_279_;
}
else
{
lean_object* v_key_283_; uint8_t v___x_284_; 
v_key_283_ = lean_array_uget_borrowed(v_keys_277_, v_i_280_);
v___x_284_ = l_Lean_instBEqExtraModUse_beq(v_k_278_, v_key_283_);
if (v___x_284_ == 0)
{
size_t v___x_285_; size_t v___x_286_; 
v___x_285_ = ((size_t)1ULL);
v___x_286_ = lean_usize_add(v_i_280_, v___x_285_);
v_i_280_ = v___x_286_;
goto _start;
}
else
{
return v___x_284_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg___boxed(lean_object* v_keys_288_, lean_object* v_k_289_, lean_object* v_miss_290_, lean_object* v_i_291_){
_start:
{
uint8_t v_miss_boxed_292_; size_t v_i_boxed_293_; uint8_t v_res_294_; lean_object* v_r_295_; 
v_miss_boxed_292_ = lean_unbox(v_miss_290_);
v_i_boxed_293_ = lean_unbox_usize(v_i_291_);
lean_dec(v_i_291_);
v_res_294_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_keys_288_, v_k_289_, v_miss_boxed_292_, v_i_boxed_293_);
lean_dec_ref(v_k_289_);
lean_dec_ref(v_keys_288_);
v_r_295_ = lean_box(v_res_294_);
return v_r_295_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_296_, size_t v_x_297_, lean_object* v_x_298_){
_start:
{
if (lean_ptr_tag(v_x_296_) == 0)
{
lean_object* v_es_299_; lean_object* v___x_300_; size_t v___x_301_; size_t v___x_302_; lean_object* v_j_303_; lean_object* v___x_304_; 
v_es_299_ = lean_ctor_get(v_x_296_, 0);
v___x_300_ = lean_box(2);
v___x_301_ = ((size_t)31ULL);
v___x_302_ = lean_usize_land(v_x_297_, v___x_301_);
v_j_303_ = lean_usize_to_nat(v___x_302_);
v___x_304_ = lean_array_get_borrowed(v___x_300_, v_es_299_, v_j_303_);
lean_dec(v_j_303_);
switch(lean_obj_tag(v___x_304_))
{
case 0:
{
lean_object* v_key_305_; uint8_t v___x_306_; 
v_key_305_ = lean_ctor_get(v___x_304_, 0);
v___x_306_ = l_Lean_instBEqExtraModUse_beq(v_x_298_, v_key_305_);
return v___x_306_;
}
case 1:
{
lean_object* v_node_307_; size_t v___x_308_; size_t v___x_309_; 
v_node_307_ = lean_ctor_get(v___x_304_, 0);
v___x_308_ = ((size_t)5ULL);
v___x_309_ = lean_usize_shift_right(v_x_297_, v___x_308_);
v_x_296_ = v_node_307_;
v_x_297_ = v___x_309_;
goto _start;
}
case 2:
{
uint8_t v___x_311_; 
v___x_311_ = 0;
return v___x_311_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_312_; uint8_t v___x_313_; size_t v_i_314_; uint8_t v___x_315_; 
v_ks_312_ = lean_ctor_get(v_x_296_, 0);
v___x_313_ = 0;
v_i_314_ = ((size_t)0ULL);
v___x_315_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_ks_312_, v_x_298_, v___x_313_, v_i_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_x_316_, lean_object* v_x_317_, lean_object* v_x_318_){
_start:
{
size_t v_x_27238__boxed_319_; uint8_t v_res_320_; lean_object* v_r_321_; 
v_x_27238__boxed_319_ = lean_unbox_usize(v_x_317_);
lean_dec(v_x_317_);
v_res_320_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg(v_x_316_, v_x_27238__boxed_319_, v_x_318_);
lean_dec_ref(v_x_318_);
lean_dec_ref(v_x_316_);
v_r_321_ = lean_box(v_res_320_);
return v_r_321_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg(lean_object* v_x_322_, lean_object* v_x_323_){
_start:
{
uint64_t v___x_324_; size_t v___x_325_; uint8_t v___x_326_; 
v___x_324_ = l_Lean_instHashableExtraModUse_hash(v_x_323_);
v___x_325_ = lean_uint64_to_usize(v___x_324_);
v___x_326_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg(v_x_322_, v___x_325_, v_x_323_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_327_, lean_object* v_x_328_){
_start:
{
uint8_t v_res_329_; lean_object* v_r_330_; 
v_res_329_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg(v_x_327_, v_x_328_);
lean_dec_ref(v_x_328_);
lean_dec_ref(v_x_327_);
v_r_330_ = lean_box(v_res_329_);
return v_r_330_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_331_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg___closed__0);
v___x_332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_332_, 0, v___x_331_);
return v___x_332_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0);
v___x_334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
lean_ctor_set(v___x_334_, 1, v___x_333_);
return v___x_334_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5___redArg();
return v___x_335_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3(void){
_start:
{
lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_336_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0);
v___x_337_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v___x_336_);
return v___x_337_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_338_ = lean_unsigned_to_nat(0u);
v___x_339_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0);
v___x_340_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_340_, 0, v___x_339_);
lean_ctor_set(v___x_340_, 1, v___x_339_);
lean_ctor_set(v___x_340_, 2, v___x_338_);
return v___x_340_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5(void){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3___redArg();
return v___x_341_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6(void){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; 
v___x_342_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5);
v___x_343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_343_, 0, v___x_342_);
lean_ctor_set(v___x_343_, 1, v___x_342_);
return v___x_343_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_344_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5);
v___x_345_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__6);
v___x_346_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__4);
v___x_347_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__3);
v___x_348_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__0);
v___x_349_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2);
v___x_350_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_350_, 0, v___x_349_);
lean_ctor_set(v___x_350_, 1, v___x_348_);
lean_ctor_set(v___x_350_, 2, v___x_347_);
lean_ctor_set(v___x_350_, 3, v___x_348_);
lean_ctor_set(v___x_350_, 4, v___x_348_);
lean_ctor_set(v___x_350_, 5, v___x_348_);
lean_ctor_set(v___x_350_, 6, v___x_346_);
lean_ctor_set(v___x_350_, 7, v___x_345_);
lean_ctor_set(v___x_350_, 8, v___x_344_);
return v___x_350_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8(void){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_351_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; 
v___x_352_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__8);
v___x_353_ = lean_thunk_pure(v___x_352_);
return v___x_353_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10(void){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; 
v___x_354_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__9);
v___x_355_ = lean_box(0);
v___x_356_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_355_);
lean_ctor_set(v___x_356_, 1, v___x_354_);
return v___x_356_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11(void){
_start:
{
lean_object* v___x_357_; lean_object* v___x_358_; 
v___x_357_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__10);
v___x_358_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_357_);
return v___x_358_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15(void){
_start:
{
lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_363_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__14));
v___x_364_ = l_Lean_stringToMessageData(v___x_363_);
return v___x_364_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17(void){
_start:
{
lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_366_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__16));
v___x_367_ = l_Lean_stringToMessageData(v___x_366_);
return v___x_367_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4___closed__0));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21(void){
_start:
{
lean_object* v_cls_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v_cls_373_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__13));
v___x_374_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__20));
v___x_375_ = l_Lean_Name_append(v___x_374_, v_cls_373_);
return v___x_375_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_377_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__22));
v___x_378_ = l_Lean_stringToMessageData(v___x_377_);
return v___x_378_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25(void){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__24));
v___x_381_ = l_Lean_stringToMessageData(v___x_380_);
return v___x_381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0(lean_object* v_mod_386_, uint8_t v_isMeta_387_, lean_object* v_hint_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___y_396_; lean_object* v___y_397_; lean_object* v___y_398_; lean_object* v___y_399_; lean_object* v___y_400_; lean_object* v___y_401_; lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v___x_429_; lean_object* v_env_430_; uint8_t v_isExporting_431_; lean_object* v_entry_432_; lean_object* v___x_433_; lean_object* v_env_434_; lean_object* v___x_435_; lean_object* v_toEnvExtension_436_; lean_object* v_addEntryFn_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v_state_443_; lean_object* v___x_445_; uint8_t v_isShared_446_; uint8_t v_isSharedCheck_532_; 
v___x_429_ = lean_st_ref_get(v___y_393_);
v_env_430_ = lean_ctor_get(v___x_429_, 0);
lean_inc_ref(v_env_430_);
lean_dec(v___x_429_);
v_isExporting_431_ = lean_ctor_get_uint8(v_env_430_, sizeof(void*)*13);
lean_dec_ref(v_env_430_);
lean_inc(v_mod_386_);
v_entry_432_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_432_, 0, v_mod_386_);
lean_ctor_set_uint8(v_entry_432_, sizeof(void*)*1, v_isExporting_431_);
lean_ctor_set_uint8(v_entry_432_, sizeof(void*)*1 + 1, v_isMeta_387_);
v___x_433_ = lean_st_ref_get(v___y_393_);
v_env_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc_ref(v_env_434_);
lean_dec(v___x_433_);
v___x_435_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_436_ = lean_ctor_get(v___x_435_, 0);
v_addEntryFn_437_ = lean_ctor_get(v___x_435_, 3);
v___x_438_ = lean_box(1);
v___x_439_ = lean_box(0);
v___x_440_ = 0;
v___x_441_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__11);
v___x_442_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_441_, v_toEnvExtension_436_, v_env_434_, v___x_438_, v___x_439_, v___x_440_);
lean_dec_ref(v_env_434_);
v_state_443_ = lean_ctor_get(v___x_442_, 1);
v_isSharedCheck_532_ = !lean_is_exclusive(v___x_442_);
if (v_isSharedCheck_532_ == 0)
{
lean_object* v_unused_533_; 
v_unused_533_ = lean_ctor_get(v___x_442_, 0);
lean_dec(v_unused_533_);
v___x_445_ = v___x_442_;
v_isShared_446_ = v_isSharedCheck_532_;
goto v_resetjp_444_;
}
else
{
lean_inc(v_state_443_);
lean_dec(v___x_442_);
v___x_445_ = lean_box(0);
v_isShared_446_ = v_isSharedCheck_532_;
goto v_resetjp_444_;
}
v___jp_395_:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v_mctx_412_; lean_object* v_zetaDeltaFVarIds_413_; lean_object* v_postponed_414_; lean_object* v_diag_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_427_; 
v___x_408_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__1);
v___x_409_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_409_, 0, v___y_407_);
lean_ctor_set(v___x_409_, 1, v___y_397_);
lean_ctor_set(v___x_409_, 2, v___y_404_);
lean_ctor_set(v___x_409_, 3, v___y_406_);
lean_ctor_set(v___x_409_, 4, v___y_399_);
lean_ctor_set(v___x_409_, 5, v___x_408_);
lean_ctor_set(v___x_409_, 6, v___y_401_);
lean_ctor_set(v___x_409_, 7, v___y_405_);
lean_ctor_set(v___x_409_, 8, v___y_403_);
lean_ctor_set(v___x_409_, 9, v___y_398_);
v___x_410_ = lean_st_ref_put(v___y_402_, v___x_409_);
v___x_411_ = lean_st_ref_take(v___y_396_);
v_mctx_412_ = lean_ctor_get(v___x_411_, 0);
v_zetaDeltaFVarIds_413_ = lean_ctor_get(v___x_411_, 2);
v_postponed_414_ = lean_ctor_get(v___x_411_, 3);
v_diag_415_ = lean_ctor_get(v___x_411_, 4);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_427_ == 0)
{
lean_object* v_unused_428_; 
v_unused_428_ = lean_ctor_get(v___x_411_, 1);
lean_dec(v_unused_428_);
v___x_417_ = v___x_411_;
v_isShared_418_ = v_isSharedCheck_427_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_diag_415_);
lean_inc(v_postponed_414_);
lean_inc(v_zetaDeltaFVarIds_413_);
lean_inc(v_mctx_412_);
lean_dec(v___x_411_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_427_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_422_; 
v___x_419_ = lean_box(0);
v___x_420_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__7);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 1, v___x_420_);
v___x_422_ = v___x_417_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_mctx_412_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_426_, 2, v_zetaDeltaFVarIds_413_);
lean_ctor_set(v_reuseFailAlloc_426_, 3, v_postponed_414_);
lean_ctor_set(v_reuseFailAlloc_426_, 4, v_diag_415_);
v___x_422_ = v_reuseFailAlloc_426_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v_tag_425_; 
v___x_423_ = lean_st_ref_put(v___y_396_, v___x_422_);
v___x_424_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_424_, 0, v___x_419_);
lean_ctor_set(v___x_424_, 1, v___y_400_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
}
}
v_resetjp_444_:
{
lean_object* v_snd_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_530_; 
v_snd_447_ = lean_ctor_get(v_state_443_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_state_443_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; 
v_unused_531_ = lean_ctor_get(v_state_443_, 0);
lean_dec(v_unused_531_);
v___x_449_ = v_state_443_;
v_isShared_450_ = v_isSharedCheck_530_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_snd_447_);
lean_dec(v_state_443_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_530_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___x_451_; uint8_t v___x_452_; 
v___x_451_ = lean_thunk_get_own(v_snd_447_);
lean_dec(v_snd_447_);
v___x_452_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg(v___x_451_, v_entry_432_);
lean_dec(v___x_451_);
if (v___x_452_ == 0)
{
lean_object* v_toCold_453_; lean_object* v_options_454_; lean_object* v_inheritedTraceOptions_455_; uint8_t v_hasTrace_456_; lean_object* v___f_457_; uint8_t v___x_458_; lean_object* v___y_460_; lean_object* v___y_461_; lean_object* v___y_462_; 
lean_del_object(v___x_449_);
v_toCold_453_ = lean_ctor_get(v___y_392_, 0);
v_options_454_ = lean_ctor_get(v_toCold_453_, 2);
v_inheritedTraceOptions_455_ = lean_ctor_get(v_toCold_453_, 11);
v_hasTrace_456_ = lean_ctor_get_uint8(v_options_454_, sizeof(void*)*1);
lean_inc(v_addEntryFn_437_);
v___f_457_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___lam__0), 3, 2);
lean_closure_set(v___f_457_, 0, v_addEntryFn_437_);
lean_closure_set(v___f_457_, 1, v_entry_432_);
v___x_458_ = 1;
if (v_hasTrace_456_ == 0)
{
lean_del_object(v___x_445_);
lean_dec(v_hint_388_);
lean_dec(v_mod_386_);
v___y_460_ = v___y_389_;
v___y_461_ = v___y_391_;
v___y_462_ = v___y_393_;
goto v___jp_459_;
}
else
{
lean_object* v_cls_488_; lean_object* v___y_490_; lean_object* v___y_491_; lean_object* v___y_499_; lean_object* v___y_500_; lean_object* v___x_512_; uint8_t v___x_513_; 
v_cls_488_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__13));
v___x_512_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__21);
v___x_513_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_455_, v_options_454_, v___x_512_);
if (v___x_513_ == 0)
{
lean_del_object(v___x_445_);
lean_dec(v_hint_388_);
lean_dec(v_mod_386_);
v___y_460_ = v___y_389_;
v___y_461_ = v___y_391_;
v___y_462_ = v___y_393_;
goto v___jp_459_;
}
else
{
lean_object* v___x_514_; lean_object* v___y_516_; 
v___x_514_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__23);
if (v_isExporting_431_ == 0)
{
lean_object* v___x_523_; 
v___x_523_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__28));
v___y_516_ = v___x_523_;
goto v___jp_515_;
}
else
{
lean_object* v___x_524_; 
v___x_524_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__29));
v___y_516_ = v___x_524_;
goto v___jp_515_;
}
v___jp_515_:
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
lean_inc_ref(v___y_516_);
v___x_517_ = l_Lean_stringToMessageData(v___y_516_);
v___x_518_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_518_, 0, v___x_514_);
lean_ctor_set(v___x_518_, 1, v___x_517_);
v___x_519_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__25);
v___x_520_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_520_, 0, v___x_518_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
if (v_isMeta_387_ == 0)
{
lean_object* v___x_521_; 
v___x_521_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__26));
v___y_499_ = v___x_520_;
v___y_500_ = v___x_521_;
goto v___jp_498_;
}
else
{
lean_object* v___x_522_; 
v___x_522_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__27));
v___y_499_ = v___x_520_;
v___y_500_ = v___x_522_;
goto v___jp_498_;
}
}
}
v___jp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_446_ == 0)
{
lean_ctor_set_tag(v___x_445_, 8);
lean_ctor_set(v___x_445_, 1, v___y_491_);
lean_ctor_set(v___x_445_, 0, v___y_490_);
v___x_493_ = v___x_445_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v___y_490_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v___y_491_);
v___x_493_ = v_reuseFailAlloc_497_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
lean_object* v___y_494_; uint8_t v___y_495_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4(v_cls_488_, v___x_493_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
lean_object* v_snd_496_; 
v_snd_496_ = lean_ctor_get(v___y_494_, 1);
lean_inc(v_snd_496_);
lean_dec(v___y_494_);
v___y_460_ = v_snd_496_;
v___y_461_ = v___y_391_;
v___y_462_ = v___y_393_;
goto v___jp_459_;
}
else
{
lean_dec_ref(v___f_457_);
struct lean_results_1 _res = {v___y_494_, v___y_495_};
return _res;
}
}
}
v___jp_498_:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
lean_inc_ref(v___y_500_);
v___x_501_ = l_Lean_stringToMessageData(v___y_500_);
v___x_502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_502_, 0, v___y_499_);
lean_ctor_set(v___x_502_, 1, v___x_501_);
v___x_503_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__15);
v___x_504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v___x_505_ = l_Lean_MessageData_ofName(v_mod_386_);
v___x_506_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_506_, 0, v___x_504_);
lean_ctor_set(v___x_506_, 1, v___x_505_);
v___x_507_ = l_Lean_Name_isAnonymous(v_hint_388_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__17);
v___x_509_ = l_Lean_MessageData_ofName(v_hint_388_);
v___x_510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_508_);
lean_ctor_set(v___x_510_, 1, v___x_509_);
v___y_490_ = v___x_506_;
v___y_491_ = v___x_510_;
goto v___jp_489_;
}
else
{
lean_object* v___x_511_; 
lean_dec(v_hint_388_);
v___x_511_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__18);
v___y_490_ = v___x_506_;
v___y_491_ = v___x_511_;
goto v___jp_489_;
}
}
}
v___jp_459_:
{
lean_object* v___x_463_; uint8_t v_logWrites_464_; 
v___x_463_ = lean_st_ref_take(v___y_462_);
v_logWrites_464_ = lean_ctor_get_uint8(v_toEnvExtension_436_, sizeof(void*)*6);
if (v_logWrites_464_ == 0)
{
lean_object* v_env_465_; lean_object* v_nextMacroScope_466_; lean_object* v_ngen_467_; lean_object* v_auxDeclNGen_468_; lean_object* v_traceState_469_; lean_object* v_recordedDeps_470_; lean_object* v_messages_471_; lean_object* v_infoState_472_; lean_object* v_snapshotTasks_473_; lean_object* v_asyncMode_474_; lean_object* v___x_475_; 
v_env_465_ = lean_ctor_get(v___x_463_, 0);
lean_inc_ref(v_env_465_);
v_nextMacroScope_466_ = lean_ctor_get(v___x_463_, 1);
lean_inc(v_nextMacroScope_466_);
v_ngen_467_ = lean_ctor_get(v___x_463_, 2);
lean_inc_ref(v_ngen_467_);
v_auxDeclNGen_468_ = lean_ctor_get(v___x_463_, 3);
lean_inc_ref(v_auxDeclNGen_468_);
v_traceState_469_ = lean_ctor_get(v___x_463_, 4);
lean_inc_ref(v_traceState_469_);
v_recordedDeps_470_ = lean_ctor_get(v___x_463_, 6);
lean_inc_ref(v_recordedDeps_470_);
v_messages_471_ = lean_ctor_get(v___x_463_, 7);
lean_inc_ref(v_messages_471_);
v_infoState_472_ = lean_ctor_get(v___x_463_, 8);
lean_inc_ref(v_infoState_472_);
v_snapshotTasks_473_ = lean_ctor_get(v___x_463_, 9);
lean_inc_ref(v_snapshotTasks_473_);
lean_dec(v___x_463_);
v_asyncMode_474_ = lean_ctor_get(v_toEnvExtension_436_, 2);
lean_inc_ref(v_toEnvExtension_436_);
v___x_475_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_436_, v_env_465_, v___f_457_, v_asyncMode_474_, v___x_439_, v___x_458_);
v___y_396_ = v___y_461_;
v___y_397_ = v_nextMacroScope_466_;
v___y_398_ = v_snapshotTasks_473_;
v___y_399_ = v_traceState_469_;
v___y_400_ = v___y_460_;
v___y_401_ = v_recordedDeps_470_;
v___y_402_ = v___y_462_;
v___y_403_ = v_infoState_472_;
v___y_404_ = v_ngen_467_;
v___y_405_ = v_messages_471_;
v___y_406_ = v_auxDeclNGen_468_;
v___y_407_ = v___x_475_;
goto v___jp_395_;
}
else
{
lean_object* v_env_476_; lean_object* v_nextMacroScope_477_; lean_object* v_ngen_478_; lean_object* v_auxDeclNGen_479_; lean_object* v_traceState_480_; lean_object* v_recordedDeps_481_; lean_object* v_messages_482_; lean_object* v_infoState_483_; lean_object* v_snapshotTasks_484_; lean_object* v_asyncMode_485_; lean_object* v___x_486_; lean_object* v___x_487_; 
v_env_476_ = lean_ctor_get(v___x_463_, 0);
lean_inc_ref(v_env_476_);
v_nextMacroScope_477_ = lean_ctor_get(v___x_463_, 1);
lean_inc(v_nextMacroScope_477_);
v_ngen_478_ = lean_ctor_get(v___x_463_, 2);
lean_inc_ref(v_ngen_478_);
v_auxDeclNGen_479_ = lean_ctor_get(v___x_463_, 3);
lean_inc_ref(v_auxDeclNGen_479_);
v_traceState_480_ = lean_ctor_get(v___x_463_, 4);
lean_inc_ref(v_traceState_480_);
v_recordedDeps_481_ = lean_ctor_get(v___x_463_, 6);
lean_inc_ref(v_recordedDeps_481_);
v_messages_482_ = lean_ctor_get(v___x_463_, 7);
lean_inc_ref(v_messages_482_);
v_infoState_483_ = lean_ctor_get(v___x_463_, 8);
lean_inc_ref(v_infoState_483_);
v_snapshotTasks_484_ = lean_ctor_get(v___x_463_, 9);
lean_inc_ref(v_snapshotTasks_484_);
lean_dec(v___x_463_);
v_asyncMode_485_ = lean_ctor_get(v_toEnvExtension_436_, 2);
lean_inc_ref_n(v_toEnvExtension_436_, 2);
v___x_486_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_436_, v_env_476_);
lean_dec_ref(v_env_476_);
v___x_487_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_436_, v___x_486_, v___f_457_, v_asyncMode_485_, v___x_439_, v___x_458_);
v___y_396_ = v___y_461_;
v___y_397_ = v_nextMacroScope_477_;
v___y_398_ = v_snapshotTasks_484_;
v___y_399_ = v_traceState_480_;
v___y_400_ = v___y_460_;
v___y_401_ = v_recordedDeps_481_;
v___y_402_ = v___y_462_;
v___y_403_ = v_infoState_483_;
v___y_404_ = v_ngen_478_;
v___y_405_ = v_messages_482_;
v___y_406_ = v_auxDeclNGen_479_;
v___y_407_ = v___x_487_;
goto v___jp_395_;
}
}
}
else
{
lean_object* v___x_525_; lean_object* v___x_527_; 
lean_del_object(v___x_445_);
lean_dec_ref_known(v_entry_432_, 1);
lean_dec(v_hint_388_);
lean_dec(v_mod_386_);
v___x_525_ = lean_box(0);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 1, v___y_389_);
lean_ctor_set(v___x_449_, 0, v___x_525_);
v___x_527_ = v___x_449_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_525_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___y_389_);
v___x_527_ = v_reuseFailAlloc_529_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
uint8_t v_tag_528_; 
v_tag_528_ = 0;
struct lean_results_1 _res = {v___x_527_, v_tag_528_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___boxed(lean_object* v_mod_534_, lean_object* v_isMeta_535_, lean_object* v_hint_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
uint8_t v_isMeta_boxed_543_; lean_object* v_res_544_; 
v_isMeta_boxed_543_ = lean_unbox(v_isMeta_535_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0(v_mod_534_, v_isMeta_boxed_543_, v_hint_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg(lean_object* v_a_545_, lean_object* v_x_546_){
_start:
{
if (!lean_is_scalar(v_x_546_))
{
lean_object* v_key_548_; lean_object* v_value_549_; lean_object* v_tail_550_; uint8_t v___x_551_; 
v_key_548_ = lean_ctor_get(v_x_546_, 0);
v_value_549_ = lean_ctor_get(v_x_546_, 1);
v_tail_550_ = lean_ctor_get(v_x_546_, 2);
v___x_551_ = lean_name_eq(v_key_548_, v_a_545_);
if (v___x_551_ == 0)
{
v_x_546_ = v_tail_550_;
goto _start;
}
else
{
lean_object* v___x_553_; 
lean_inc(v_value_549_);
v___x_553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_553_, 0, v_value_549_);
return v___x_553_;
}
}
else
{
lean_object* v___x_547_; 
v___x_547_ = lean_box(0);
return v___x_547_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg___boxed(lean_object* v_a_554_, lean_object* v_x_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg(v_a_554_, v_x_555_);
lean_dec(v_x_555_);
lean_dec(v_a_554_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg(lean_object* v_m_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_buckets_559_; lean_object* v___x_560_; uint64_t v___y_562_; 
v_buckets_559_ = lean_ctor_get(v_m_557_, 1);
v___x_560_ = lean_array_get_size(v_buckets_559_);
if (lean_obj_tag(v_a_558_) == 0)
{
uint64_t v___x_576_; 
v___x_576_ = 1723ULL;
v___y_562_ = v___x_576_;
goto v___jp_561_;
}
else
{
uint64_t v_hash_577_; 
v_hash_577_ = lean_ctor_get_uint64(v_a_558_, sizeof(void*)*2);
v___y_562_ = v_hash_577_;
goto v___jp_561_;
}
v___jp_561_:
{
uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v_fold_565_; uint64_t v___x_566_; uint64_t v___x_567_; uint64_t v___x_568_; size_t v___x_569_; size_t v___x_570_; size_t v___x_571_; size_t v___x_572_; size_t v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_563_ = 32ULL;
v___x_564_ = lean_uint64_shift_right(v___y_562_, v___x_563_);
v_fold_565_ = lean_uint64_xor(v___y_562_, v___x_564_);
v___x_566_ = 16ULL;
v___x_567_ = lean_uint64_shift_right(v_fold_565_, v___x_566_);
v___x_568_ = lean_uint64_xor(v_fold_565_, v___x_567_);
v___x_569_ = lean_uint64_to_usize(v___x_568_);
v___x_570_ = lean_usize_of_nat(v___x_560_);
v___x_571_ = ((size_t)1ULL);
v___x_572_ = lean_usize_sub(v___x_570_, v___x_571_);
v___x_573_ = lean_usize_land(v___x_569_, v___x_572_);
v___x_574_ = lean_array_uget_borrowed(v_buckets_559_, v___x_573_);
v___x_575_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg(v_a_558_, v___x_574_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg___boxed(lean_object* v_m_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg(v_m_578_, v_a_579_);
lean_dec(v_a_579_);
lean_dec_ref(v_m_578_);
return v_res_580_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1(lean_object* v___x_581_, lean_object* v_declName_582_, lean_object* v_as_583_, size_t v_sz_584_, size_t v_i_585_, lean_object* v_b_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_){
_start:
{
uint8_t v___x_593_; 
v___x_593_ = lean_usize_dec_lt(v_i_585_, v_sz_584_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; uint8_t v_tag_595_; 
lean_dec(v_declName_582_);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v_b_586_);
lean_ctor_set(v___x_594_, 1, v___y_587_);
v_tag_595_ = 0;
struct lean_results_1 _res = {v___x_594_, v_tag_595_};
return _res;
}
else
{
lean_object* v___x_596_; lean_object* v_modules_597_; lean_object* v___x_598_; lean_object* v_a_599_; lean_object* v___x_600_; lean_object* v_toImport_601_; lean_object* v_module_602_; lean_object* v___x_603_; uint8_t v___x_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v___x_596_ = l_Lean_Environment_header(v___x_581_);
v_modules_597_ = lean_ctor_get(v___x_596_, 3);
lean_inc_ref(v_modules_597_);
lean_dec_ref(v___x_596_);
v___x_598_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_599_ = lean_array_uget_borrowed(v_as_583_, v_i_585_);
v___x_600_ = lean_array_get(v___x_598_, v_modules_597_, v_a_599_);
lean_dec_ref(v_modules_597_);
v_toImport_601_ = lean_ctor_get(v___x_600_, 0);
lean_inc_ref(v_toImport_601_);
lean_dec(v___x_600_);
v_module_602_ = lean_ctor_get(v_toImport_601_, 0);
lean_inc(v_module_602_);
lean_dec_ref(v_toImport_601_);
v___x_603_ = lean_box(0);
v___x_604_ = 0;
lean_inc(v_declName_582_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0(v_module_602_, v___x_604_, v_declName_582_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v_snd_607_; size_t v___x_608_; size_t v___x_609_; 
v_snd_607_ = lean_ctor_get(v___y_605_, 1);
lean_inc(v_snd_607_);
lean_dec(v___y_605_);
v___x_608_ = ((size_t)1ULL);
v___x_609_ = lean_usize_add(v_i_585_, v___x_608_);
v_i_585_ = v___x_609_;
v_b_586_ = v___x_603_;
v___y_587_ = v_snd_607_;
goto _start;
}
else
{
lean_dec(v_declName_582_);
struct lean_results_1 _res = {v___y_605_, v___y_606_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1___boxed(lean_object* v___x_612_, lean_object* v_declName_613_, lean_object* v_as_614_, lean_object* v_sz_615_, lean_object* v_i_616_, lean_object* v_b_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_){
_start:
{
size_t v_sz_boxed_624_; size_t v_i_boxed_625_; lean_object* v_res_626_; 
v_sz_boxed_624_ = lean_unbox_usize(v_sz_615_);
lean_dec(v_sz_615_);
v_i_boxed_625_ = lean_unbox_usize(v_i_616_);
lean_dec(v_i_616_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1(v___x_612_, v_declName_613_, v_as_614_, v_sz_boxed_624_, v_i_boxed_625_, v_b_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_);
v_res_626_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_626_, 0, _res.v0);
}
lean_dec(v___y_622_);
lean_dec_ref(v___y_621_);
lean_dec(v___y_620_);
lean_dec_ref(v___y_619_);
lean_dec_ref(v_as_614_);
lean_dec_ref(v___x_612_);
return v_res_626_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0(void){
_start:
{
lean_object* v___x_627_; 
v___x_627_ = l_Std_HashMap_instInhabited___redArg();
return v___x_627_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1(void){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__0);
v___x_629_ = lean_thunk_pure(v___x_628_);
return v___x_629_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_630_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__1);
v___x_631_ = lean_box(0);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_630_);
return v___x_632_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__2);
v___x_634_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_633_);
return v___x_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0(lean_object* v_declName_637_, uint8_t v_isMeta_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v___x_645_; lean_object* v_env_650_; lean_object* v___y_652_; lean_object* v___y_653_; lean_object* v___x_669_; 
v___x_645_ = lean_st_ref_get(v___y_643_);
v_env_650_ = lean_ctor_get(v___x_645_, 0);
lean_inc_ref(v_env_650_);
lean_dec(v___x_645_);
v___x_669_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_650_, v_declName_637_);
if (!lean_is_scalar(v___x_669_))
{
lean_object* v_val_670_; lean_object* v___x_671_; lean_object* v_modules_672_; lean_object* v___x_673_; uint8_t v___x_674_; 
v_val_670_ = lean_ctor_get(v___x_669_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v___x_669_, 1);
v___x_671_ = l_Lean_Environment_header(v_env_650_);
v_modules_672_ = lean_ctor_get(v___x_671_, 3);
lean_inc_ref(v_modules_672_);
lean_dec_ref(v___x_671_);
v___x_673_ = lean_array_get_size(v_modules_672_);
v___x_674_ = lean_nat_dec_lt(v_val_670_, v___x_673_);
if (v___x_674_ == 0)
{
lean_dec_ref(v_modules_672_);
lean_dec(v_val_670_);
lean_dec_ref(v_env_650_);
lean_dec(v_declName_637_);
goto v___jp_646_;
}
else
{
lean_object* v___x_675_; lean_object* v___x_676_; uint8_t v___y_678_; 
v___x_675_ = lean_array_fget(v_modules_672_, v_val_670_);
lean_dec(v_val_670_);
lean_dec_ref(v_modules_672_);
v___x_676_ = lean_st_ref_get(v___y_643_);
if (v_isMeta_638_ == 0)
{
lean_dec(v___x_676_);
v___y_678_ = v_isMeta_638_;
goto v___jp_677_;
}
else
{
lean_object* v_env_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_env_697_ = lean_ctor_get(v___x_676_, 0);
lean_inc_ref(v_env_697_);
lean_dec(v___x_676_);
v___x_698_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_697_, v_declName_637_);
lean_inc(v_declName_637_);
v___x_699_ = l_Lean_isMarkedMeta(v_env_697_, v_declName_637_, v___x_698_);
lean_dec(v___x_698_);
lean_dec_ref(v_env_697_);
if (v___x_699_ == 0)
{
v___y_678_ = v_isMeta_638_;
goto v___jp_677_;
}
else
{
uint8_t v___x_700_; 
v___x_700_ = 0;
v___y_678_ = v___x_700_;
goto v___jp_677_;
}
}
v___jp_677_:
{
lean_object* v_toImport_679_; lean_object* v_module_680_; lean_object* v___y_681_; uint8_t v___y_682_; 
v_toImport_679_ = lean_ctor_get(v___x_675_, 0);
lean_inc_ref(v_toImport_679_);
lean_dec(v___x_675_);
v_module_680_ = lean_ctor_get(v_toImport_679_, 0);
lean_inc(v_module_680_);
lean_dec_ref(v_toImport_679_);
lean_inc(v_declName_637_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0(v_module_680_, v___y_678_, v_declName_637_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_object* v_snd_683_; lean_object* v___x_684_; lean_object* v_toEnvExtension_685_; lean_object* v___x_686_; lean_object* v___x_687_; uint8_t v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v_state_691_; lean_object* v_snd_692_; lean_object* v___x_693_; lean_object* v___x_694_; 
v_snd_683_ = lean_ctor_get(v___y_681_, 1);
lean_inc(v_snd_683_);
lean_dec(v___y_681_);
v___x_684_ = l_Lean_indirectModUseExt;
v_toEnvExtension_685_ = lean_ctor_get(v___x_684_, 0);
v___x_686_ = lean_box(1);
v___x_687_ = lean_box(0);
v___x_688_ = 0;
v___x_689_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__3);
v___x_690_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_689_, v_toEnvExtension_685_, v_env_650_, v___x_686_, v___x_687_, v___x_688_);
v_state_691_ = lean_ctor_get(v___x_690_, 1);
lean_inc(v_state_691_);
lean_dec(v___x_690_);
v_snd_692_ = lean_ctor_get(v_state_691_, 1);
lean_inc(v_snd_692_);
lean_dec(v_state_691_);
v___x_693_ = lean_thunk_get_own(v_snd_692_);
lean_dec(v_snd_692_);
v___x_694_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg(v___x_693_, v_declName_637_);
lean_dec(v___x_693_);
if (!lean_is_scalar(v___x_694_))
{
lean_object* v_val_696_; 
v_val_696_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_val_696_);
lean_dec_ref_known(v___x_694_, 1);
v___y_652_ = v_snd_683_;
v___y_653_ = v_val_696_;
goto v___jp_651_;
}
else
{
lean_object* v___x_695_; 
v___x_695_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___closed__4));
v___y_652_ = v_snd_683_;
v___y_653_ = v___x_695_;
goto v___jp_651_;
}
}
else
{
lean_dec_ref(v_env_650_);
lean_dec(v_declName_637_);
struct lean_results_1 _res = {v___y_681_, v___y_682_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_650_);
lean_dec(v_declName_637_);
goto v___jp_646_;
}
v___jp_646_:
{
lean_object* v___x_647_; lean_object* v___x_648_; uint8_t v_tag_649_; 
v___x_647_ = lean_box(0);
v___x_648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set(v___x_648_, 1, v___y_639_);
v_tag_649_ = 0;
struct lean_results_1 _res = {v___x_648_, v_tag_649_};
return _res;
}
v___jp_651_:
{
lean_object* v___x_654_; size_t v_sz_655_; size_t v___x_656_; lean_object* v___y_657_; uint8_t v___y_658_; 
v___x_654_ = lean_box(0);
v_sz_655_ = lean_array_size(v___y_653_);
v___x_656_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__1(v_env_650_, v_declName_637_, v___y_653_, v_sz_655_, v___x_656_, v___x_654_, v___y_652_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
lean_dec_ref(v___y_653_);
lean_dec_ref(v_env_650_);
if (v___y_658_ == 0)
{
lean_object* v_snd_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_667_; 
v_snd_659_ = lean_ctor_get(v___y_657_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v___y_657_);
if (v_isSharedCheck_667_ == 0)
{
lean_object* v_unused_668_; 
v_unused_668_ = lean_ctor_get(v___y_657_, 0);
lean_dec(v_unused_668_);
v___x_661_ = v___y_657_;
v_isShared_662_ = v_isSharedCheck_667_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_snd_659_);
lean_dec(v___y_657_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_667_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
lean_ctor_set(v___x_661_, 0, v___x_654_);
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_654_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v_snd_659_);
v___x_664_ = v_reuseFailAlloc_666_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
uint8_t v_tag_665_; 
v_tag_665_ = 0;
struct lean_results_1 _res = {v___x_664_, v_tag_665_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_657_, v___y_658_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0___boxed(lean_object* v_declName_701_, lean_object* v_isMeta_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
uint8_t v_isMeta_boxed_709_; lean_object* v_res_710_; 
v_isMeta_boxed_709_ = lean_unbox(v_isMeta_702_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0(v_declName_701_, v_isMeta_boxed_709_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
v_res_710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_710_, 0, _res.v0);
}
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
return v_res_710_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe___lam__1(lean_object* v_e_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_){
_start:
{
lean_object* v___y_728_; lean_object* v_f_732_; uint8_t v___x_733_; 
v_f_732_ = l_Lean_Expr_getAppFn(v_e_720_);
v___x_733_ = l_Lean_Expr_isConst(v_f_732_);
if (v___x_733_ == 0)
{
lean_dec_ref(v_f_732_);
lean_dec_ref(v_e_720_);
v___y_728_ = v___y_721_;
goto v___jp_727_;
}
else
{
lean_object* v_declName_734_; lean_object* v___x_735_; lean_object* v_env_736_; uint8_t v___x_737_; 
v_declName_734_ = l_Lean_Expr_constName_x21(v_f_732_);
lean_dec_ref(v_f_732_);
v___x_735_ = lean_st_ref_get(v___y_725_);
v_env_736_ = lean_ctor_get(v___x_735_, 0);
lean_inc_ref(v_env_736_);
lean_dec(v___x_735_);
lean_inc(v_declName_734_);
v___x_737_ = l_Lean_Meta_isCoeDecl(v_env_736_, v_declName_734_);
lean_dec_ref(v_env_736_);
if (v___x_737_ == 0)
{
lean_dec(v_declName_734_);
lean_dec_ref(v_e_720_);
v___y_728_ = v___y_721_;
goto v___jp_727_;
}
else
{
lean_object* v___y_738_; uint8_t v___y_739_; 
lean_inc(v_declName_734_);
lean_inc_ref(v_e_720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_recProjTarget(v_e_720_, v_declName_734_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
v___y_738_ = _res.v0;
v___y_739_ = _res.v1;
}
if (v___y_739_ == 0)
{
uint8_t v___x_740_; lean_object* v___y_741_; uint8_t v___y_742_; 
v___x_740_ = 0;
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0(v___y_738_, v___x_740_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
v___y_741_ = _res.v0;
v___y_742_ = _res.v1;
}
if (v___y_742_ == 0)
{
lean_object* v_snd_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_781_; 
v_snd_743_ = lean_ctor_get(v___y_741_, 1);
v_isSharedCheck_781_ = !lean_is_exclusive(v___y_741_);
if (v_isSharedCheck_781_ == 0)
{
lean_object* v_unused_782_; 
v_unused_782_ = lean_ctor_get(v___y_741_, 0);
lean_dec(v_unused_782_);
v___x_745_ = v___y_741_;
v_isShared_746_ = v_isSharedCheck_781_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_snd_743_);
lean_dec(v___y_741_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_781_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___y_747_; uint8_t v___y_748_; 
lean_inc_ref(v_e_720_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_720_, v___x_740_, v___y_722_, v___y_723_, v___y_724_, v___y_725_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
if (v___y_748_ == 0)
{
if (lean_obj_tag(v___y_747_) == 1)
{
lean_object* v_val_749_; lean_object* v___x_751_; uint8_t v_isShared_752_; uint8_t v_isSharedCheck_779_; 
v_val_749_ = lean_ctor_get(v___y_747_, 0);
v_isSharedCheck_779_ = !lean_is_exclusive(v___y_747_);
if (v_isSharedCheck_779_ == 0)
{
v___x_751_ = v___y_747_;
v_isShared_752_ = v_isSharedCheck_779_;
goto v_resetjp_750_;
}
else
{
lean_inc(v_val_749_);
lean_dec(v___y_747_);
v___x_751_ = lean_box(0);
v_isShared_752_ = v_isSharedCheck_779_;
goto v_resetjp_750_;
}
v_resetjp_750_:
{
lean_object* v___y_754_; lean_object* v___y_764_; lean_object* v___x_773_; uint8_t v___x_774_; 
v___x_773_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__3));
v___x_774_ = lean_name_eq(v_declName_734_, v___x_773_);
lean_dec(v_declName_734_);
if (v___x_774_ == 0)
{
lean_dec_ref(v_e_720_);
v___y_754_ = v_snd_743_;
goto v___jp_753_;
}
else
{
uint8_t v___x_775_; 
v___x_775_ = l_Lean_Expr_isApp(v_e_720_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; 
lean_dec_ref(v_e_720_);
v___x_776_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__4));
v___y_764_ = v___x_776_;
goto v___jp_763_;
}
else
{
lean_object* v___x_777_; lean_object* v___x_778_; 
v___x_777_ = l_Lean_Expr_getAppNumArgs(v_e_720_);
v___x_778_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_777_, v_e_720_);
lean_dec_ref(v_e_720_);
lean_dec(v___x_777_);
v___y_764_ = v___x_778_;
goto v___jp_763_;
}
}
v___jp_753_:
{
lean_object* v___x_755_; lean_object* v___x_757_; 
v___x_755_ = l_Lean_Expr_headBeta(v_val_749_);
lean_dec(v_val_749_);
if (v_isShared_752_ == 0)
{
lean_ctor_set(v___x_751_, 0, v___x_755_);
v___x_757_ = v___x_751_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_762_; 
v_reuseFailAlloc_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_762_, 0, v___x_755_);
v___x_757_ = v_reuseFailAlloc_762_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
lean_object* v___x_759_; 
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 1, v___y_754_);
lean_ctor_set(v___x_745_, 0, v___x_757_);
v___x_759_ = v___x_745_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_761_; 
v_reuseFailAlloc_761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_761_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_761_, 1, v___y_754_);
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
v___jp_763_:
{
lean_object* v___x_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_765_ = lean_unsigned_to_nat(2u);
v___x_766_ = lean_array_get_size(v___y_764_);
v___x_767_ = lean_nat_dec_lt(v___x_765_, v___x_766_);
if (v___x_767_ == 0)
{
lean_dec_ref(v___y_764_);
v___y_754_ = v_snd_743_;
goto v___jp_753_;
}
else
{
lean_object* v___x_768_; lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_768_ = lean_array_fget(v___y_764_, v___x_765_);
lean_dec_ref(v___y_764_);
v___x_769_ = l_Lean_Expr_getAppFn(v___x_768_);
lean_dec(v___x_768_);
v___x_770_ = l_Lean_Expr_isConst(v___x_769_);
if (v___x_770_ == 0)
{
lean_dec_ref(v___x_769_);
v___y_754_ = v_snd_743_;
goto v___jp_753_;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; 
v___x_771_ = l_Lean_Expr_constName_x21(v___x_769_);
lean_dec_ref(v___x_769_);
v___x_772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_772_, 0, v___x_771_);
lean_ctor_set(v___x_772_, 1, v_snd_743_);
v___y_754_ = v___x_772_;
goto v___jp_753_;
}
}
}
}
}
else
{
lean_dec(v___y_747_);
lean_del_object(v___x_745_);
lean_dec(v_declName_734_);
lean_dec_ref(v_e_720_);
v___y_728_ = v_snd_743_;
goto v___jp_727_;
}
}
else
{
uint8_t v_tag_780_; 
lean_del_object(v___x_745_);
lean_dec(v_snd_743_);
lean_dec(v_declName_734_);
lean_dec_ref(v_e_720_);
v_tag_780_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_780_};
return _res;
}
}
}
else
{
uint8_t v_tag_783_; 
lean_dec(v_declName_734_);
lean_dec_ref(v_e_720_);
v_tag_783_ = 1;
struct lean_results_1 _res = {v___y_741_, v_tag_783_};
return _res;
}
}
else
{
uint8_t v_tag_784_; 
lean_dec(v_declName_734_);
lean_dec(v___y_721_);
lean_dec_ref(v_e_720_);
v_tag_784_ = 1;
struct lean_results_1 _res = {v___y_738_, v_tag_784_};
return _res;
}
}
}
v___jp_727_:
{
lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v_tag_731_; 
v___x_729_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__0));
v___x_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_730_, 0, v___x_729_);
lean_ctor_set(v___x_730_, 1, v___y_728_);
v_tag_731_ = 0;
struct lean_results_1 _res = {v___x_730_, v_tag_731_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___lam__1___boxed(lean_object* v_e_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_){
_start:
{
lean_object* v_res_792_; 
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe___lam__1(v_e_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_);
v_res_792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_792_, 0, _res.v0);
}
lean_dec(v___y_790_);
lean_dec_ref(v___y_789_);
lean_dec(v___y_788_);
lean_dec_ref(v___y_787_);
return v_res_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0(lean_object* v_k_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v_b_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___x_802_; 
lean_inc(v___y_800_);
lean_inc_ref(v___y_799_);
lean_inc(v___y_798_);
lean_inc_ref(v___y_797_);
lean_inc(v___y_794_);
v___x_802_ = lean_apply_8(v_k_793_, v_b_796_, v___y_794_, v___y_795_, v___y_797_, v___y_798_, v___y_799_, v___y_800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_802_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_802_);
lean_dec_ref(v___x_802_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0___boxed(lean_object* v_k_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v_b_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_){
_start:
{
lean_object* v_res_812_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0(v_k_803_, v___y_804_, v___y_805_, v_b_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_);
v_res_812_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_812_, 0, _res.v0);
}
lean_dec(v___y_810_);
lean_dec_ref(v___y_809_);
lean_dec(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v___y_804_);
return v_res_812_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(lean_object* v_name_813_, uint8_t v_bi_814_, lean_object* v_type_815_, lean_object* v_k_816_, uint8_t v_kind_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v___f_825_; lean_object* v___y_826_; uint8_t v___y_827_; 
lean_inc(v___y_818_);
v___f_825_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_825_, 0, v_k_816_);
lean_closure_set(v___f_825_, 1, v___y_818_);
lean_closure_set(v___f_825_, 2, v___y_819_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_813_, v_bi_814_, v_type_815_, v___f_825_, v_kind_817_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v___y_826_ = _res.v0;
v___y_827_ = _res.v1;
}
if (v___y_827_ == 0)
{
uint8_t v_tag_828_; 
v_tag_828_ = 0;
struct lean_results_1 _res = {v___y_826_, v_tag_828_};
return _res;
}
else
{
uint8_t v_tag_829_; 
v_tag_829_ = 1;
struct lean_results_1 _res = {v___y_826_, v_tag_829_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___boxed(lean_object* v_name_830_, lean_object* v_bi_831_, lean_object* v_type_832_, lean_object* v_k_833_, lean_object* v_kind_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
uint8_t v_bi_boxed_842_; uint8_t v_kind_boxed_843_; lean_object* v_res_844_; 
v_bi_boxed_842_ = lean_unbox(v_bi_831_);
v_kind_boxed_843_ = lean_unbox(v_kind_834_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(v_name_830_, v_bi_boxed_842_, v_type_832_, v_k_833_, v_kind_boxed_843_, v___y_835_, v___y_836_, v___y_837_, v___y_838_, v___y_839_, v___y_840_);
v_res_844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_844_, 0, _res.v0);
}
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v___y_837_);
lean_dec(v___y_835_);
return v_res_844_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg(lean_object* v_name_845_, lean_object* v_type_846_, lean_object* v_val_847_, lean_object* v_k_848_, uint8_t v_nondep_849_, uint8_t v_kind_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
lean_object* v___f_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
lean_inc(v___y_851_);
v___f_858_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg___lam__0___boxed), 9, 3);
lean_closure_set(v___f_858_, 0, v_k_848_);
lean_closure_set(v___f_858_, 1, v___y_851_);
lean_closure_set(v___f_858_, 2, v___y_852_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_845_, v_type_846_, v_val_847_, v___f_858_, v_nondep_849_, v_kind_850_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
uint8_t v_tag_861_; 
v_tag_861_ = 0;
struct lean_results_1 _res = {v___y_859_, v_tag_861_};
return _res;
}
else
{
uint8_t v_tag_862_; 
v_tag_862_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_862_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg___boxed(lean_object* v_name_863_, lean_object* v_type_864_, lean_object* v_val_865_, lean_object* v_k_866_, lean_object* v_nondep_867_, lean_object* v_kind_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_){
_start:
{
uint8_t v_nondep_boxed_876_; uint8_t v_kind_boxed_877_; lean_object* v_res_878_; 
v_nondep_boxed_876_ = lean_unbox(v_nondep_867_);
v_kind_boxed_877_ = lean_unbox(v_kind_868_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg(v_name_863_, v_type_864_, v_val_865_, v_k_866_, v_nondep_boxed_876_, v_kind_boxed_877_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_);
v_res_878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_878_, 0, _res.v0);
}
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_869_);
return v_res_878_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2(lean_object* v___x_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
lean_object* v___x_886_; uint8_t v_tag_887_; 
v___x_886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_886_, 0, v___x_879_);
lean_ctor_set(v___x_886_, 1, v___y_880_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v___x_886_, v_tag_887_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2___boxed(lean_object* v___x_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2(v___x_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec_ref(v___y_890_);
return v_res_895_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30___redArg(lean_object* v_x_896_, lean_object* v_x_897_){
_start:
{
if (!lean_is_scalar(v_x_897_))
{
lean_object* v_key_898_; lean_object* v_value_899_; lean_object* v_tail_900_; lean_object* v___x_902_; uint8_t v_isShared_903_; uint8_t v_isSharedCheck_923_; 
v_key_898_ = lean_ctor_get(v_x_897_, 0);
v_value_899_ = lean_ctor_get(v_x_897_, 1);
v_tail_900_ = lean_ctor_get(v_x_897_, 2);
v_isSharedCheck_923_ = !lean_is_exclusive(v_x_897_);
if (v_isSharedCheck_923_ == 0)
{
v___x_902_ = v_x_897_;
v_isShared_903_ = v_isSharedCheck_923_;
goto v_resetjp_901_;
}
else
{
lean_inc(v_tail_900_);
lean_inc(v_value_899_);
lean_inc(v_key_898_);
lean_dec(v_x_897_);
v___x_902_ = lean_box(0);
v_isShared_903_ = v_isSharedCheck_923_;
goto v_resetjp_901_;
}
v_resetjp_901_:
{
lean_object* v___x_904_; uint64_t v___x_905_; uint64_t v___x_906_; uint64_t v___x_907_; uint64_t v_fold_908_; uint64_t v___x_909_; uint64_t v___x_910_; uint64_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; size_t v___x_915_; size_t v___x_916_; lean_object* v___x_917_; lean_object* v___x_919_; 
v___x_904_ = lean_array_get_size(v_x_896_);
v___x_905_ = l_Lean_ExprStructEq_hash(v_key_898_);
v___x_906_ = 32ULL;
v___x_907_ = lean_uint64_shift_right(v___x_905_, v___x_906_);
v_fold_908_ = lean_uint64_xor(v___x_905_, v___x_907_);
v___x_909_ = 16ULL;
v___x_910_ = lean_uint64_shift_right(v_fold_908_, v___x_909_);
v___x_911_ = lean_uint64_xor(v_fold_908_, v___x_910_);
v___x_912_ = lean_uint64_to_usize(v___x_911_);
v___x_913_ = lean_usize_of_nat(v___x_904_);
v___x_914_ = ((size_t)1ULL);
v___x_915_ = lean_usize_sub(v___x_913_, v___x_914_);
v___x_916_ = lean_usize_land(v___x_912_, v___x_915_);
v___x_917_ = lean_array_uget_borrowed(v_x_896_, v___x_916_);
lean_inc(v___x_917_);
if (v_isShared_903_ == 0)
{
lean_ctor_set(v___x_902_, 2, v___x_917_);
v___x_919_ = v___x_902_;
goto v_reusejp_918_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_key_898_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v_value_899_);
lean_ctor_set(v_reuseFailAlloc_922_, 2, v___x_917_);
v___x_919_ = v_reuseFailAlloc_922_;
goto v_reusejp_918_;
}
v_reusejp_918_:
{
lean_object* v___x_920_; 
v___x_920_ = lean_array_uset(v_x_896_, v___x_916_, v___x_919_);
v_x_896_ = v___x_920_;
v_x_897_ = v_tail_900_;
goto _start;
}
}
}
else
{
return v_x_896_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29___redArg(lean_object* v_i_924_, lean_object* v_source_925_, lean_object* v_target_926_){
_start:
{
lean_object* v___x_927_; uint8_t v___x_928_; 
v___x_927_ = lean_array_get_size(v_source_925_);
v___x_928_ = lean_nat_dec_lt(v_i_924_, v___x_927_);
if (v___x_928_ == 0)
{
lean_dec_ref(v_source_925_);
lean_dec(v_i_924_);
return v_target_926_;
}
else
{
lean_object* v_xs_929_; lean_object* v_es_930_; lean_object* v___x_931_; lean_object* v_source_932_; lean_object* v_target_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v_xs_929_ = lean_ensure_exclusive_array(v_source_925_);
v_es_930_ = lean_array_fget_borrowed(v_xs_929_, v_i_924_);
v___x_931_ = lean_box(0);
v_source_932_ = lean_array_fset_exclusive_no_dec(v_xs_929_, v_i_924_, v___x_931_);
v_target_933_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30___redArg(v_target_926_, v_es_930_);
v___x_934_ = lean_unsigned_to_nat(1u);
v___x_935_ = lean_nat_add(v_i_924_, v___x_934_);
lean_dec(v_i_924_);
v_i_924_ = v___x_935_;
v_source_925_ = v_source_932_;
v_target_926_ = v_target_933_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27___redArg(lean_object* v_data_937_){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v_nbuckets_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_938_ = lean_array_get_size(v_data_937_);
v___x_939_ = lean_unsigned_to_nat(2u);
v_nbuckets_940_ = lean_nat_mul(v___x_938_, v___x_939_);
v___x_941_ = lean_unsigned_to_nat(0u);
v___x_942_ = lean_box(0);
v___x_943_ = lean_mk_array(v_nbuckets_940_, v___x_942_);
v___x_944_ = lean_array_propagate_mark(v_data_937_, v___x_943_);
v___x_945_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29___redArg(v___x_941_, v_data_937_, v___x_944_);
return v___x_945_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg(lean_object* v_a_946_, lean_object* v_x_947_){
_start:
{
if (!lean_is_scalar(v_x_947_))
{
lean_object* v_key_949_; lean_object* v_tail_950_; uint8_t v___x_951_; 
v_key_949_ = lean_ctor_get(v_x_947_, 0);
v_tail_950_ = lean_ctor_get(v_x_947_, 2);
v___x_951_ = l_Lean_ExprStructEq_beq(v_key_949_, v_a_946_);
if (v___x_951_ == 0)
{
v_x_947_ = v_tail_950_;
goto _start;
}
else
{
return v___x_951_;
}
}
else
{
uint8_t v___x_948_; 
v___x_948_ = 0;
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg___boxed(lean_object* v_a_953_, lean_object* v_x_954_){
_start:
{
uint8_t v_res_955_; lean_object* v_r_956_; 
v_res_955_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg(v_a_953_, v_x_954_);
lean_dec(v_x_954_);
lean_dec_ref(v_a_953_);
v_r_956_ = lean_box(v_res_955_);
return v_r_956_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28___redArg(lean_object* v_a_957_, lean_object* v_b_958_, lean_object* v_x_959_){
_start:
{
if (!lean_is_scalar(v_x_959_))
{
lean_object* v_key_960_; lean_object* v_value_961_; lean_object* v_tail_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_974_; 
v_key_960_ = lean_ctor_get(v_x_959_, 0);
v_value_961_ = lean_ctor_get(v_x_959_, 1);
v_tail_962_ = lean_ctor_get(v_x_959_, 2);
v_isSharedCheck_974_ = !lean_is_exclusive(v_x_959_);
if (v_isSharedCheck_974_ == 0)
{
v___x_964_ = v_x_959_;
v_isShared_965_ = v_isSharedCheck_974_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_tail_962_);
lean_inc(v_value_961_);
lean_inc(v_key_960_);
lean_dec(v_x_959_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_974_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
uint8_t v___x_966_; 
v___x_966_ = l_Lean_ExprStructEq_beq(v_key_960_, v_a_957_);
if (v___x_966_ == 0)
{
lean_object* v___x_967_; lean_object* v___x_969_; 
v___x_967_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28___redArg(v_a_957_, v_b_958_, v_tail_962_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 2, v___x_967_);
v___x_969_ = v___x_964_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_key_960_);
lean_ctor_set(v_reuseFailAlloc_970_, 1, v_value_961_);
lean_ctor_set(v_reuseFailAlloc_970_, 2, v___x_967_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
else
{
lean_object* v___x_972_; 
lean_dec(v_value_961_);
lean_dec(v_key_960_);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 1, v_b_958_);
lean_ctor_set(v___x_964_, 0, v_a_957_);
v___x_972_ = v___x_964_;
goto v_reusejp_971_;
}
else
{
lean_object* v_reuseFailAlloc_973_; 
v_reuseFailAlloc_973_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_973_, 0, v_a_957_);
lean_ctor_set(v_reuseFailAlloc_973_, 1, v_b_958_);
lean_ctor_set(v_reuseFailAlloc_973_, 2, v_tail_962_);
v___x_972_ = v_reuseFailAlloc_973_;
goto v_reusejp_971_;
}
v_reusejp_971_:
{
return v___x_972_;
}
}
}
}
else
{
lean_dec(v_b_958_);
lean_dec_ref(v_a_957_);
return v_x_959_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18___redArg(lean_object* v_m_975_, lean_object* v_a_976_, lean_object* v_b_977_){
_start:
{
lean_object* v_size_978_; lean_object* v_buckets_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_1022_; 
v_size_978_ = lean_ctor_get(v_m_975_, 0);
v_buckets_979_ = lean_ctor_get(v_m_975_, 1);
v_isSharedCheck_1022_ = !lean_is_exclusive(v_m_975_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_981_ = v_m_975_;
v_isShared_982_ = v_isSharedCheck_1022_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_buckets_979_);
lean_inc(v_size_978_);
lean_dec(v_m_975_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_1022_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; uint64_t v___x_984_; uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v_fold_987_; uint64_t v___x_988_; uint64_t v___x_989_; uint64_t v___x_990_; size_t v___x_991_; size_t v___x_992_; size_t v___x_993_; size_t v___x_994_; size_t v___x_995_; lean_object* v_bkt_996_; uint8_t v___x_997_; 
v___x_983_ = lean_array_get_size(v_buckets_979_);
v___x_984_ = l_Lean_ExprStructEq_hash(v_a_976_);
v___x_985_ = 32ULL;
v___x_986_ = lean_uint64_shift_right(v___x_984_, v___x_985_);
v_fold_987_ = lean_uint64_xor(v___x_984_, v___x_986_);
v___x_988_ = 16ULL;
v___x_989_ = lean_uint64_shift_right(v_fold_987_, v___x_988_);
v___x_990_ = lean_uint64_xor(v_fold_987_, v___x_989_);
v___x_991_ = lean_uint64_to_usize(v___x_990_);
v___x_992_ = lean_usize_of_nat(v___x_983_);
v___x_993_ = ((size_t)1ULL);
v___x_994_ = lean_usize_sub(v___x_992_, v___x_993_);
v___x_995_ = lean_usize_land(v___x_991_, v___x_994_);
v_bkt_996_ = lean_array_uget_borrowed(v_buckets_979_, v___x_995_);
v___x_997_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg(v_a_976_, v_bkt_996_);
if (v___x_997_ == 0)
{
lean_object* v___x_998_; lean_object* v_size_x27_999_; lean_object* v___x_1000_; lean_object* v_buckets_x27_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_998_ = lean_unsigned_to_nat(1u);
v_size_x27_999_ = lean_nat_add(v_size_978_, v___x_998_);
lean_dec(v_size_978_);
lean_inc(v_bkt_996_);
v___x_1000_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1000_, 0, v_a_976_);
lean_ctor_set(v___x_1000_, 1, v_b_977_);
lean_ctor_set(v___x_1000_, 2, v_bkt_996_);
v_buckets_x27_1001_ = lean_array_uset(v_buckets_979_, v___x_995_, v___x_1000_);
v___x_1002_ = lean_unsigned_to_nat(4u);
v___x_1003_ = lean_nat_mul(v_size_x27_999_, v___x_1002_);
v___x_1004_ = lean_unsigned_to_nat(3u);
v___x_1005_ = lean_nat_div(v___x_1003_, v___x_1004_);
lean_dec(v___x_1003_);
v___x_1006_ = lean_array_get_size(v_buckets_x27_1001_);
v___x_1007_ = lean_nat_dec_le(v___x_1005_, v___x_1006_);
lean_dec(v___x_1005_);
if (v___x_1007_ == 0)
{
lean_object* v_val_1008_; lean_object* v___x_1010_; 
v_val_1008_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27___redArg(v_buckets_x27_1001_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v_val_1008_);
lean_ctor_set(v___x_981_, 0, v_size_x27_999_);
v___x_1010_ = v___x_981_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_size_x27_999_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_val_1008_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
else
{
lean_object* v___x_1013_; 
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v_buckets_x27_1001_);
lean_ctor_set(v___x_981_, 0, v_size_x27_999_);
v___x_1013_ = v___x_981_;
goto v_reusejp_1012_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_size_x27_999_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v_buckets_x27_1001_);
v___x_1013_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1012_;
}
v_reusejp_1012_:
{
return v___x_1013_;
}
}
}
else
{
lean_object* v___x_1015_; lean_object* v_buckets_x27_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1020_; 
lean_inc(v_bkt_996_);
v___x_1015_ = lean_box(0);
v_buckets_x27_1016_ = lean_array_uset(v_buckets_979_, v___x_995_, v___x_1015_);
v___x_1017_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28___redArg(v_a_976_, v_b_977_, v_bkt_996_);
v___x_1018_ = lean_array_uset(v_buckets_x27_1016_, v___x_995_, v___x_1017_);
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 1, v___x_1018_);
v___x_1020_ = v___x_981_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_size_978_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v___x_1018_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2(lean_object* v_a_1023_, lean_object* v_e_1024_, lean_object* v_fst_1025_){
_start:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v___x_1027_ = lean_st_ref_take(v_a_1023_);
v___x_1028_ = lean_box(0);
v___x_1029_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18___redArg(v___x_1027_, v_e_1024_, v_fst_1025_);
v___x_1030_ = lean_st_ref_put(v_a_1023_, v___x_1029_);
return v___x_1028_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2___boxed(lean_object* v_a_1031_, lean_object* v_e_1032_, lean_object* v_fst_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v_res_1035_; 
v_res_1035_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2(v_a_1031_, v_e_1032_, v_fst_1033_);
lean_dec(v_a_1031_);
return v_res_1035_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; 
v___x_1041_ = l_Lean_maxRecDepthErrorMessage;
v___x_1042_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1042_, 0, v___x_1041_);
return v___x_1042_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___x_1044_; 
v___x_1043_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__3);
v___x_1044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1043_);
return v___x_1044_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5(void){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1045_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__4);
v___x_1046_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__2));
v___x_1047_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1046_);
lean_ctor_set(v___x_1047_, 1, v___x_1045_);
return v___x_1047_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg(lean_object* v_ref_1048_){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; uint8_t v_tag_1052_; 
v___x_1050_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___closed__5);
v___x_1051_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1051_, 0, v_ref_1048_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
v_tag_1052_ = 1;
struct lean_results_1 _res = {v___x_1051_, v_tag_1052_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg___boxed(lean_object* v_ref_1053_, lean_object* v___y_1054_){
_start:
{
lean_object* v_res_1055_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg(v_ref_1053_);
v_res_1055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1055_, 0, _res.v0);
}
return v_res_1055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg(lean_object* v_x_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v___y_1065_; lean_object* v_toCold_1070_; lean_object* v_currRecDepth_1071_; lean_object* v_ref_1072_; uint16_t v_optionFlags_1073_; uint8_t v_suppressElabErrors_1074_; uint8_t v_checkDeprecated_1075_; uint8_t v_isRecordingDeps_1076_; lean_object* v_maxRecDepth_1082_; lean_object* v___x_1083_; uint8_t v___x_1084_; 
v_toCold_1070_ = lean_ctor_get(v___y_1061_, 0);
v_currRecDepth_1071_ = lean_ctor_get(v___y_1061_, 1);
v_ref_1072_ = lean_ctor_get(v___y_1061_, 2);
v_optionFlags_1073_ = lean_ctor_get_uint16(v___y_1061_, sizeof(void*)*3);
v_suppressElabErrors_1074_ = lean_ctor_get_uint8(v___y_1061_, sizeof(void*)*3 + 2);
v_checkDeprecated_1075_ = lean_ctor_get_uint8(v___y_1061_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1076_ = lean_ctor_get_uint8(v___y_1061_, sizeof(void*)*3 + 4);
v_maxRecDepth_1082_ = lean_ctor_get(v_toCold_1070_, 3);
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = lean_nat_dec_eq(v_maxRecDepth_1082_, v___x_1083_);
if (v___x_1084_ == 0)
{
uint8_t v___x_1085_; 
v___x_1085_ = lean_nat_dec_eq(v_currRecDepth_1071_, v_maxRecDepth_1082_);
if (v___x_1085_ == 0)
{
goto v___jp_1077_;
}
else
{
lean_object* v___x_1086_; 
lean_dec(v___y_1058_);
lean_dec_ref(v_x_1056_);
lean_inc(v_ref_1072_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg(v_ref_1072_);
v___x_1086_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1086_, 0, _res.v0);
}
v___y_1065_ = v___x_1086_;
goto v___jp_1064_;
}
}
else
{
goto v___jp_1077_;
}
v___jp_1064_:
{
if (lean_ptr_tag(v___y_1065_) == 0)
{
lean_object* v_a_1066_; uint8_t v_tag_1067_; 
v_a_1066_ = lean_ctor_get(v___y_1065_, 0);
lean_inc(v_a_1066_);
lean_dec_ref_known(v___y_1065_, 1);
v_tag_1067_ = 0;
struct lean_results_1 _res = {v_a_1066_, v_tag_1067_};
return _res;
}
else
{
lean_object* v_a_1068_; uint8_t v_tag_1069_; 
v_a_1068_ = lean_ctor_get(v___y_1065_, 0);
lean_inc(v_a_1068_);
lean_dec_ref_known(v___y_1065_, 1);
v_tag_1069_ = 1;
struct lean_results_1 _res = {v_a_1068_, v_tag_1069_};
return _res;
}
}
v___jp_1077_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1078_ = lean_unsigned_to_nat(1u);
v___x_1079_ = lean_nat_add(v_currRecDepth_1071_, v___x_1078_);
lean_inc(v_ref_1072_);
lean_inc_ref(v_toCold_1070_);
v___x_1080_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1080_, 0, v_toCold_1070_);
lean_ctor_set(v___x_1080_, 1, v___x_1079_);
lean_ctor_set(v___x_1080_, 2, v_ref_1072_);
lean_ctor_set_uint16(v___x_1080_, sizeof(void*)*3, v_optionFlags_1073_);
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*3 + 2, v_suppressElabErrors_1074_);
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*3 + 3, v_checkDeprecated_1075_);
lean_ctor_set_uint8(v___x_1080_, sizeof(void*)*3 + 4, v_isRecordingDeps_1076_);
lean_inc(v___y_1062_);
lean_inc(v___y_1060_);
lean_inc_ref(v___y_1059_);
lean_inc(v___y_1057_);
v___x_1081_ = lean_apply_7(v_x_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___x_1080_, v___y_1062_, lean_box(0));
v___y_1065_ = v___x_1081_;
goto v___jp_1064_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg___boxed(lean_object* v_x_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
lean_object* v_res_1095_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg(v_x_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
v_res_1095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1095_, 0, _res.v0);
}
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1088_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg(lean_object* v_a_1096_, lean_object* v_x_1097_){
_start:
{
if (!lean_is_scalar(v_x_1097_))
{
lean_object* v_key_1099_; lean_object* v_value_1100_; lean_object* v_tail_1101_; uint8_t v___x_1102_; 
v_key_1099_ = lean_ctor_get(v_x_1097_, 0);
v_value_1100_ = lean_ctor_get(v_x_1097_, 1);
v_tail_1101_ = lean_ctor_get(v_x_1097_, 2);
v___x_1102_ = l_Lean_ExprStructEq_beq(v_key_1099_, v_a_1096_);
if (v___x_1102_ == 0)
{
v_x_1097_ = v_tail_1101_;
goto _start;
}
else
{
lean_object* v___x_1104_; 
lean_inc(v_value_1100_);
v___x_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1104_, 0, v_value_1100_);
return v___x_1104_;
}
}
else
{
lean_object* v___x_1098_; 
v___x_1098_ = lean_box(0);
return v___x_1098_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg___boxed(lean_object* v_a_1105_, lean_object* v_x_1106_){
_start:
{
lean_object* v_res_1107_; 
v_res_1107_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg(v_a_1105_, v_x_1106_);
lean_dec(v_x_1106_);
lean_dec_ref(v_a_1105_);
return v_res_1107_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg(lean_object* v_m_1108_, lean_object* v_a_1109_){
_start:
{
lean_object* v_buckets_1110_; lean_object* v___x_1111_; uint64_t v___x_1112_; uint64_t v___x_1113_; uint64_t v___x_1114_; uint64_t v_fold_1115_; uint64_t v___x_1116_; uint64_t v___x_1117_; uint64_t v___x_1118_; size_t v___x_1119_; size_t v___x_1120_; size_t v___x_1121_; size_t v___x_1122_; size_t v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; 
v_buckets_1110_ = lean_ctor_get(v_m_1108_, 1);
v___x_1111_ = lean_array_get_size(v_buckets_1110_);
v___x_1112_ = l_Lean_ExprStructEq_hash(v_a_1109_);
v___x_1113_ = 32ULL;
v___x_1114_ = lean_uint64_shift_right(v___x_1112_, v___x_1113_);
v_fold_1115_ = lean_uint64_xor(v___x_1112_, v___x_1114_);
v___x_1116_ = 16ULL;
v___x_1117_ = lean_uint64_shift_right(v_fold_1115_, v___x_1116_);
v___x_1118_ = lean_uint64_xor(v_fold_1115_, v___x_1117_);
v___x_1119_ = lean_uint64_to_usize(v___x_1118_);
v___x_1120_ = lean_usize_of_nat(v___x_1111_);
v___x_1121_ = ((size_t)1ULL);
v___x_1122_ = lean_usize_sub(v___x_1120_, v___x_1121_);
v___x_1123_ = lean_usize_land(v___x_1119_, v___x_1122_);
v___x_1124_ = lean_array_uget_borrowed(v_buckets_1110_, v___x_1123_);
v___x_1125_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg(v_a_1109_, v___x_1124_);
return v___x_1125_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg___boxed(lean_object* v_m_1126_, lean_object* v_a_1127_){
_start:
{
lean_object* v_res_1128_; 
v_res_1128_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg(v_m_1126_, v_a_1127_);
lean_dec_ref(v_a_1127_);
lean_dec_ref(v_m_1126_);
return v_res_1128_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0(lean_object* v_00_u03b1_1129_, lean_object* v_x_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_){
_start:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; uint8_t v_tag_1139_; 
v___x_1137_ = lean_apply_1(v_x_1130_, lean_box(0));
v___x_1138_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_ctor_set(v___x_1138_, 1, v___y_1131_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___x_1138_, v_tag_1139_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0___boxed(lean_object* v_00_u03b1_1140_, lean_object* v_x_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v_res_1148_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0(v_00_u03b1_1140_, v_x_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_);
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0___boxed(lean_object* v_fvars_1149_, lean_object* v_pre_1150_, lean_object* v_post_1151_, lean_object* v_usedLetOnly_1152_, lean_object* v_skipConstInApp_1153_, lean_object* v_skipInstances_1154_, lean_object* v_body_1155_, lean_object* v_x_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_){
_start:
{
uint8_t v_usedLetOnly_boxed_1164_; uint8_t v_skipConstInApp_boxed_1165_; uint8_t v_skipInstances_boxed_1166_; lean_object* v_res_1167_; 
v_usedLetOnly_boxed_1164_ = lean_unbox(v_usedLetOnly_1152_);
v_skipConstInApp_boxed_1165_ = lean_unbox(v_skipConstInApp_1153_);
v_skipInstances_boxed_1166_ = lean_unbox(v_skipInstances_1154_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0(v_fvars_1149_, v_pre_1150_, v_post_1151_, v_usedLetOnly_boxed_1164_, v_skipConstInApp_boxed_1165_, v_skipInstances_boxed_1166_, v_body_1155_, v_x_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v___y_1162_);
lean_dec_ref(v___y_1161_);
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1157_);
return v_res_1167_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11(lean_object* v_pre_1169_, lean_object* v_post_1170_, uint8_t v_usedLetOnly_1171_, uint8_t v_skipConstInApp_1172_, uint8_t v_skipInstances_1173_, size_t v_sz_1174_, size_t v_i_1175_, lean_object* v_bs_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
uint8_t v___x_1184_; 
v___x_1184_ = lean_usize_dec_lt(v_i_1175_, v_sz_1174_);
if (v___x_1184_ == 0)
{
lean_object* v___x_1185_; uint8_t v_tag_1186_; 
lean_dec_ref(v_post_1170_);
lean_dec_ref(v_pre_1169_);
v___x_1185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1185_, 0, v_bs_1176_);
lean_ctor_set(v___x_1185_, 1, v___y_1178_);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
else
{
lean_object* v_v_1187_; lean_object* v___x_1188_; lean_object* v_bs_x27_1189_; lean_object* v___y_1190_; uint8_t v___y_1191_; 
v_v_1187_ = lean_array_uget(v_bs_1176_, v_i_1175_);
v___x_1188_ = lean_unsigned_to_nat(0u);
v_bs_x27_1189_ = lean_array_uset(v_bs_1176_, v_i_1175_, v___x_1188_);
lean_inc_ref(v_post_1170_);
lean_inc_ref(v_pre_1169_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1169_, v_post_1170_, v_usedLetOnly_1171_, v_skipConstInApp_1172_, v_skipInstances_1173_, v_v_1187_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
v___y_1190_ = _res.v0;
v___y_1191_ = _res.v1;
}
if (v___y_1191_ == 0)
{
lean_object* v_fst_1192_; lean_object* v_snd_1193_; size_t v___x_1194_; size_t v___x_1195_; lean_object* v___x_1196_; 
v_fst_1192_ = lean_ctor_get(v___y_1190_, 0);
lean_inc(v_fst_1192_);
v_snd_1193_ = lean_ctor_get(v___y_1190_, 1);
lean_inc(v_snd_1193_);
lean_dec(v___y_1190_);
v___x_1194_ = ((size_t)1ULL);
v___x_1195_ = lean_usize_add(v_i_1175_, v___x_1194_);
v___x_1196_ = lean_array_uset(v_bs_x27_1189_, v_i_1175_, v_fst_1192_);
v_i_1175_ = v___x_1195_;
v_bs_1176_ = v___x_1196_;
v___y_1178_ = v_snd_1193_;
goto _start;
}
else
{
uint8_t v_tag_1199_; 
lean_dec_ref(v_bs_x27_1189_);
lean_dec_ref(v_post_1170_);
lean_dec_ref(v_pre_1169_);
v_tag_1199_ = 1;
struct lean_results_1 _res = {v___y_1190_, v_tag_1199_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(lean_object* v_pre_1200_, lean_object* v_post_1201_, uint8_t v_usedLetOnly_1202_, uint8_t v_skipConstInApp_1203_, uint8_t v_skipInstances_1204_, lean_object* v_e_1205_, lean_object* v_a_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
lean_object* v___x_1213_; 
lean_inc_ref(v_post_1201_);
lean_inc(v___y_1211_);
lean_inc_ref(v___y_1210_);
lean_inc(v___y_1209_);
lean_inc_ref(v___y_1208_);
lean_inc_ref(v_e_1205_);
v___x_1213_ = lean_apply_7(v_post_1201_, v_e_1205_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, lean_box(0));
if (lean_ptr_tag(v___x_1213_) == 0)
{
lean_object* v_a_1214_; lean_object* v_fst_1215_; lean_object* v_snd_1216_; lean_object* v___x_1218_; uint8_t v_isShared_1219_; uint8_t v_isSharedCheck_1234_; 
v_a_1214_ = lean_ctor_get(v___x_1213_, 0);
lean_inc(v_a_1214_);
lean_dec_ref_known(v___x_1213_, 1);
v_fst_1215_ = lean_ctor_get(v_a_1214_, 0);
v_snd_1216_ = lean_ctor_get(v_a_1214_, 1);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_a_1214_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1218_ = v_a_1214_;
v_isShared_1219_ = v_isSharedCheck_1234_;
goto v_resetjp_1217_;
}
else
{
lean_inc(v_snd_1216_);
lean_inc(v_fst_1215_);
lean_dec(v_a_1214_);
v___x_1218_ = lean_box(0);
v_isShared_1219_ = v_isSharedCheck_1234_;
goto v_resetjp_1217_;
}
v_resetjp_1217_:
{
lean_object* v___y_1221_; 
switch(lean_obj_tag(v_fst_1215_))
{
case 0:
{
lean_object* v_e_1226_; lean_object* v___x_1227_; uint8_t v_tag_1228_; 
lean_del_object(v___x_1218_);
lean_dec_ref(v_e_1205_);
lean_dec_ref(v_post_1201_);
lean_dec_ref(v_pre_1200_);
v_e_1226_ = lean_ctor_get(v_fst_1215_, 0);
lean_inc_ref(v_e_1226_);
lean_dec_ref_known(v_fst_1215_, 1);
v___x_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1227_, 0, v_e_1226_);
lean_ctor_set(v___x_1227_, 1, v_snd_1216_);
v_tag_1228_ = 0;
struct lean_results_1 _res = {v___x_1227_, v_tag_1228_};
return _res;
}
case 1:
{
lean_object* v_e_1229_; 
lean_del_object(v___x_1218_);
lean_dec_ref(v_e_1205_);
v_e_1229_ = lean_ctor_get(v_fst_1215_, 0);
lean_inc_ref(v_e_1229_);
lean_dec_ref_known(v_fst_1215_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1200_, v_post_1201_, v_usedLetOnly_1202_, v_skipConstInApp_1203_, v_skipInstances_1204_, v_e_1229_, v_a_1206_, v_snd_1216_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_);
}
case 2:
{
lean_object* v_e_x3f_1232_; 
lean_dec_ref(v_post_1201_);
lean_dec_ref(v_pre_1200_);
v_e_x3f_1232_ = lean_ctor_get(v_fst_1215_, 0);
lean_inc(v_e_x3f_1232_);
lean_dec_ref_known(v_fst_1215_, 1);
if (!lean_is_scalar(v_e_x3f_1232_))
{
lean_object* v_val_1233_; 
lean_dec_ref(v_e_1205_);
v_val_1233_ = lean_ctor_get(v_e_x3f_1232_, 0);
lean_inc(v_val_1233_);
lean_dec_ref_known(v_e_x3f_1232_, 1);
v___y_1221_ = v_val_1233_;
goto v___jp_1220_;
}
else
{
v___y_1221_ = v_e_1205_;
goto v___jp_1220_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1220_:
{
lean_object* v___x_1223_; 
if (v_isShared_1219_ == 0)
{
lean_ctor_set(v___x_1218_, 0, v___y_1221_);
v___x_1223_ = v___x_1218_;
goto v_reusejp_1222_;
}
else
{
lean_object* v_reuseFailAlloc_1225_; 
v_reuseFailAlloc_1225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1225_, 0, v___y_1221_);
lean_ctor_set(v_reuseFailAlloc_1225_, 1, v_snd_1216_);
v___x_1223_ = v_reuseFailAlloc_1225_;
goto v_reusejp_1222_;
}
v_reusejp_1222_:
{
uint8_t v_tag_1224_; 
v_tag_1224_ = 0;
struct lean_results_1 _res = {v___x_1223_, v_tag_1224_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1235_; uint8_t v_tag_1236_; 
lean_dec_ref(v_e_1205_);
lean_dec_ref(v_post_1201_);
lean_dec_ref(v_pre_1200_);
v_a_1235_ = lean_ctor_get(v___x_1213_, 0);
lean_inc(v_a_1235_);
lean_dec_ref_known(v___x_1213_, 1);
v_tag_1236_ = 1;
struct lean_results_1 _res = {v_a_1235_, v_tag_1236_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0(lean_object* v_pre_1237_, lean_object* v_post_1238_, uint8_t v_usedLetOnly_1239_, uint8_t v_skipConstInApp_1240_, uint8_t v_skipInstances_1241_, lean_object* v___x_1242_, lean_object* v___y_1243_, lean_object* v_b_1244_, lean_object* v_a_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_){
_start:
{
lean_object* v___y_1252_; uint8_t v___y_1253_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1237_, v_post_1238_, v_usedLetOnly_1239_, v_skipConstInApp_1240_, v_skipInstances_1241_, v___x_1242_, v___y_1243_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_);
v___y_1252_ = _res.v0;
v___y_1253_ = _res.v1;
}
if (v___y_1253_ == 0)
{
lean_object* v_fst_1254_; lean_object* v_snd_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1265_; 
v_fst_1254_ = lean_ctor_get(v___y_1252_, 0);
v_snd_1255_ = lean_ctor_get(v___y_1252_, 1);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___y_1252_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1257_ = v___y_1252_;
v_isShared_1258_ = v_isSharedCheck_1265_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_snd_1255_);
lean_inc(v_fst_1254_);
lean_dec(v___y_1252_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1265_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1262_; 
v___x_1259_ = lean_array_fset(v_b_1244_, v_a_1245_, v_fst_1254_);
v___x_1260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 0, v___x_1260_);
v___x_1262_ = v___x_1257_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_snd_1255_);
v___x_1262_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
uint8_t v_tag_1263_; 
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
}
}
else
{
uint8_t v_tag_1266_; 
lean_dec_ref(v_b_1244_);
v_tag_1266_ = 1;
struct lean_results_1 _res = {v___y_1252_, v_tag_1266_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0___boxed(lean_object* v_pre_1267_, lean_object* v_post_1268_, lean_object* v_usedLetOnly_1269_, lean_object* v_skipConstInApp_1270_, lean_object* v_skipInstances_1271_, lean_object* v___x_1272_, lean_object* v___y_1273_, lean_object* v_b_1274_, lean_object* v_a_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
uint8_t v_usedLetOnly_boxed_1282_; uint8_t v_skipConstInApp_boxed_1283_; uint8_t v_skipInstances_boxed_1284_; lean_object* v_res_1285_; 
v_usedLetOnly_boxed_1282_ = lean_unbox(v_usedLetOnly_1269_);
v_skipConstInApp_boxed_1283_ = lean_unbox(v_skipConstInApp_1270_);
v_skipInstances_boxed_1284_ = lean_unbox(v_skipInstances_1271_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0(v_pre_1267_, v_post_1268_, v_usedLetOnly_boxed_1282_, v_skipConstInApp_boxed_1283_, v_skipInstances_boxed_1284_, v___x_1272_, v___y_1273_, v_b_1274_, v_a_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v_a_1275_);
lean_dec(v___y_1273_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg(lean_object* v_upperBound_1286_, lean_object* v___x_1287_, lean_object* v_pre_1288_, lean_object* v_post_1289_, uint8_t v_usedLetOnly_1290_, uint8_t v_skipConstInApp_1291_, uint8_t v_skipInstances_1292_, lean_object* v_a_1293_, lean_object* v_b_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_){
_start:
{
lean_object* v___y_1303_; uint8_t v___x_1326_; 
v___x_1326_ = lean_nat_dec_lt(v_a_1293_, v_upperBound_1286_);
if (v___x_1326_ == 0)
{
lean_object* v___x_1327_; uint8_t v_tag_1328_; 
lean_dec(v_a_1293_);
lean_dec_ref(v_post_1289_);
lean_dec_ref(v_pre_1288_);
v___x_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1327_, 0, v_b_1294_);
lean_ctor_set(v___x_1327_, 1, v___y_1296_);
v_tag_1328_ = 0;
struct lean_results_1 _res = {v___x_1327_, v_tag_1328_};
return _res;
}
else
{
lean_object* v___x_1329_; lean_object* v___x_1330_; uint8_t v___x_1331_; 
v___x_1329_ = lean_array_fget_borrowed(v_b_1294_, v_a_1293_);
v___x_1330_ = lean_array_get_size(v___x_1287_);
v___x_1331_ = lean_nat_dec_lt(v_a_1293_, v___x_1330_);
if (v___x_1331_ == 0)
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___f_1335_; 
lean_inc(v___x_1329_);
v___x_1332_ = lean_box(v_usedLetOnly_1290_);
v___x_1333_ = lean_box(v_skipConstInApp_1291_);
v___x_1334_ = lean_box(v_skipInstances_1292_);
lean_inc(v_a_1293_);
lean_inc(v___y_1295_);
lean_inc_ref(v_post_1289_);
lean_inc_ref(v_pre_1288_);
v___f_1335_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0___boxed), 15, 9);
lean_closure_set(v___f_1335_, 0, v_pre_1288_);
lean_closure_set(v___f_1335_, 1, v_post_1289_);
lean_closure_set(v___f_1335_, 2, v___x_1332_);
lean_closure_set(v___f_1335_, 3, v___x_1333_);
lean_closure_set(v___f_1335_, 4, v___x_1334_);
lean_closure_set(v___f_1335_, 5, v___x_1329_);
lean_closure_set(v___f_1335_, 6, v___y_1295_);
lean_closure_set(v___f_1335_, 7, v_b_1294_);
lean_closure_set(v___f_1335_, 8, v_a_1293_);
v___y_1303_ = v___f_1335_;
goto v___jp_1302_;
}
else
{
lean_object* v___x_1336_; uint8_t v_isInstance_1337_; 
v___x_1336_ = lean_array_fget_borrowed(v___x_1287_, v_a_1293_);
v_isInstance_1337_ = lean_ctor_get_uint8(v___x_1336_, sizeof(void*)*1 + 4);
if (v_isInstance_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___f_1341_; 
lean_inc(v___x_1329_);
v___x_1338_ = lean_box(v_usedLetOnly_1290_);
v___x_1339_ = lean_box(v_skipConstInApp_1291_);
v___x_1340_ = lean_box(v_skipInstances_1292_);
lean_inc(v_a_1293_);
lean_inc(v___y_1295_);
lean_inc_ref(v_post_1289_);
lean_inc_ref(v_pre_1288_);
v___f_1341_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__0___boxed), 15, 9);
lean_closure_set(v___f_1341_, 0, v_pre_1288_);
lean_closure_set(v___f_1341_, 1, v_post_1289_);
lean_closure_set(v___f_1341_, 2, v___x_1338_);
lean_closure_set(v___f_1341_, 3, v___x_1339_);
lean_closure_set(v___f_1341_, 4, v___x_1340_);
lean_closure_set(v___f_1341_, 5, v___x_1329_);
lean_closure_set(v___f_1341_, 6, v___y_1295_);
lean_closure_set(v___f_1341_, 7, v_b_1294_);
lean_closure_set(v___f_1341_, 8, v_a_1293_);
v___y_1303_ = v___f_1341_;
goto v___jp_1302_;
}
else
{
lean_object* v___x_1342_; lean_object* v___f_1343_; 
v___x_1342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1342_, 0, v_b_1294_);
v___f_1343_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___lam__2___boxed), 7, 1);
lean_closure_set(v___f_1343_, 0, v___x_1342_);
v___y_1303_ = v___f_1343_;
goto v___jp_1302_;
}
}
}
v___jp_1302_:
{
lean_object* v___x_1304_; 
lean_inc(v___y_1300_);
lean_inc_ref(v___y_1299_);
lean_inc(v___y_1298_);
lean_inc_ref(v___y_1297_);
v___x_1304_ = lean_apply_6(v___y_1303_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, lean_box(0));
if (lean_ptr_tag(v___x_1304_) == 0)
{
lean_object* v_a_1305_; lean_object* v_fst_1306_; 
v_a_1305_ = lean_ctor_get(v___x_1304_, 0);
lean_inc(v_a_1305_);
lean_dec_ref_known(v___x_1304_, 1);
v_fst_1306_ = lean_ctor_get(v_a_1305_, 0);
lean_inc(v_fst_1306_);
if (lean_obj_tag(v_fst_1306_) == 0)
{
lean_object* v_snd_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1316_; 
lean_dec(v_a_1293_);
lean_dec_ref(v_post_1289_);
lean_dec_ref(v_pre_1288_);
v_snd_1307_ = lean_ctor_get(v_a_1305_, 1);
v_isSharedCheck_1316_ = !lean_is_exclusive(v_a_1305_);
if (v_isSharedCheck_1316_ == 0)
{
lean_object* v_unused_1317_; 
v_unused_1317_ = lean_ctor_get(v_a_1305_, 0);
lean_dec(v_unused_1317_);
v___x_1309_ = v_a_1305_;
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_snd_1307_);
lean_dec(v_a_1305_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1316_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v_a_1311_; lean_object* v___x_1313_; 
v_a_1311_ = lean_ctor_get(v_fst_1306_, 0);
lean_inc(v_a_1311_);
lean_dec_ref_known(v_fst_1306_, 1);
if (v_isShared_1310_ == 0)
{
lean_ctor_set(v___x_1309_, 0, v_a_1311_);
v___x_1313_ = v___x_1309_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1315_; 
v_reuseFailAlloc_1315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1315_, 0, v_a_1311_);
lean_ctor_set(v_reuseFailAlloc_1315_, 1, v_snd_1307_);
v___x_1313_ = v_reuseFailAlloc_1315_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
uint8_t v_tag_1314_; 
v_tag_1314_ = 0;
struct lean_results_1 _res = {v___x_1313_, v_tag_1314_};
return _res;
}
}
}
else
{
lean_object* v_snd_1318_; lean_object* v_a_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v_snd_1318_ = lean_ctor_get(v_a_1305_, 1);
lean_inc(v_snd_1318_);
lean_dec(v_a_1305_);
v_a_1319_ = lean_ctor_get(v_fst_1306_, 0);
lean_inc(v_a_1319_);
lean_dec_ref_known(v_fst_1306_, 1);
v___x_1320_ = lean_unsigned_to_nat(1u);
v___x_1321_ = lean_nat_add(v_a_1293_, v___x_1320_);
lean_dec(v_a_1293_);
v_a_1293_ = v___x_1321_;
v_b_1294_ = v_a_1319_;
v___y_1296_ = v_snd_1318_;
goto _start;
}
}
else
{
lean_object* v_a_1324_; uint8_t v_tag_1325_; 
lean_dec(v_a_1293_);
lean_dec_ref(v_post_1289_);
lean_dec_ref(v_pre_1288_);
v_a_1324_ = lean_ctor_get(v___x_1304_, 0);
lean_inc(v_a_1324_);
lean_dec_ref_known(v___x_1304_, 1);
v_tag_1325_ = 1;
struct lean_results_1 _res = {v_a_1324_, v_tag_1325_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0(lean_object* v_fvars_1344_, lean_object* v_pre_1345_, lean_object* v_post_1346_, uint8_t v_usedLetOnly_1347_, uint8_t v_skipConstInApp_1348_, uint8_t v_skipInstances_1349_, lean_object* v_body_1350_, lean_object* v_x_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v___x_1359_; 
v___x_1359_ = lean_array_push(v_fvars_1344_, v_x_1351_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15(v_pre_1345_, v_post_1346_, v_usedLetOnly_1347_, v_skipConstInApp_1348_, v_skipInstances_1349_, v___x_1359_, v_body_1350_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0___boxed(lean_object* v_fvars_1362_, lean_object* v_pre_1363_, lean_object* v_post_1364_, lean_object* v_usedLetOnly_1365_, lean_object* v_skipConstInApp_1366_, lean_object* v_skipInstances_1367_, lean_object* v_body_1368_, lean_object* v_x_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
uint8_t v_usedLetOnly_boxed_1377_; uint8_t v_skipConstInApp_boxed_1378_; uint8_t v_skipInstances_boxed_1379_; lean_object* v_res_1380_; 
v_usedLetOnly_boxed_1377_ = lean_unbox(v_usedLetOnly_1365_);
v_skipConstInApp_boxed_1378_ = lean_unbox(v_skipConstInApp_1366_);
v_skipInstances_boxed_1379_ = lean_unbox(v_skipInstances_1367_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0(v_fvars_1362_, v_pre_1363_, v_post_1364_, v_usedLetOnly_boxed_1377_, v_skipConstInApp_boxed_1378_, v_skipInstances_boxed_1379_, v_body_1368_, v_x_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v_res_1380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1380_, 0, _res.v0);
}
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
lean_dec(v___y_1370_);
return v_res_1380_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15(lean_object* v_pre_1381_, lean_object* v_post_1382_, uint8_t v_usedLetOnly_1383_, uint8_t v_skipConstInApp_1384_, uint8_t v_skipInstances_1385_, lean_object* v_fvars_1386_, lean_object* v_e_1387_, lean_object* v_a_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_){
_start:
{
if (lean_ptr_tag(v_e_1387_) == 6)
{
lean_object* v_binderName_1395_; lean_object* v_binderType_1396_; lean_object* v_body_1397_; uint8_t v_binderInfo_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___f_1402_; lean_object* v___x_1403_; lean_object* v___y_1404_; uint8_t v___y_1405_; 
v_binderName_1395_ = lean_ctor_get(v_e_1387_, 0);
lean_inc(v_binderName_1395_);
v_binderType_1396_ = lean_ctor_get(v_e_1387_, 1);
lean_inc_ref(v_binderType_1396_);
v_body_1397_ = lean_ctor_get(v_e_1387_, 2);
lean_inc_ref(v_body_1397_);
v_binderInfo_1398_ = lean_ctor_get_uint8(v_e_1387_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1387_, 3);
v___x_1399_ = lean_box(v_usedLetOnly_1383_);
v___x_1400_ = lean_box(v_skipConstInApp_1384_);
v___x_1401_ = lean_box(v_skipInstances_1385_);
lean_inc_ref(v_post_1382_);
lean_inc_ref(v_pre_1381_);
lean_inc_ref(v_fvars_1386_);
v___f_1402_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___lam__0___boxed), 15, 7);
lean_closure_set(v___f_1402_, 0, v_fvars_1386_);
lean_closure_set(v___f_1402_, 1, v_pre_1381_);
lean_closure_set(v___f_1402_, 2, v_post_1382_);
lean_closure_set(v___f_1402_, 3, v___x_1399_);
lean_closure_set(v___f_1402_, 4, v___x_1400_);
lean_closure_set(v___f_1402_, 5, v___x_1401_);
lean_closure_set(v___f_1402_, 6, v_body_1397_);
v___x_1403_ = lean_expr_instantiate_rev(v_binderType_1396_, v_fvars_1386_);
lean_dec_ref(v_fvars_1386_);
lean_dec_ref(v_binderType_1396_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1381_, v_post_1382_, v_usedLetOnly_1383_, v_skipConstInApp_1384_, v_skipInstances_1385_, v___x_1403_, v_a_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
lean_object* v_fst_1406_; lean_object* v_snd_1407_; uint8_t v___x_1408_; 
v_fst_1406_ = lean_ctor_get(v___y_1404_, 0);
lean_inc(v_fst_1406_);
v_snd_1407_ = lean_ctor_get(v___y_1404_, 1);
lean_inc(v_snd_1407_);
lean_dec(v___y_1404_);
v___x_1408_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(v_binderName_1395_, v_binderInfo_1398_, v_fst_1406_, v___f_1402_, v___x_1408_, v_a_1388_, v_snd_1407_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
}
else
{
lean_dec_ref(v___f_1402_);
lean_dec(v_binderName_1395_);
struct lean_results_1 _res = {v___y_1404_, v___y_1405_};
return _res;
}
}
else
{
lean_object* v___x_1411_; lean_object* v___y_1412_; uint8_t v___y_1413_; 
v___x_1411_ = lean_expr_instantiate_rev(v_e_1387_, v_fvars_1386_);
lean_dec_ref(v_e_1387_);
lean_inc_ref(v_post_1382_);
lean_inc_ref(v_pre_1381_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1381_, v_post_1382_, v_usedLetOnly_1383_, v_skipConstInApp_1384_, v_skipInstances_1385_, v___x_1411_, v_a_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
lean_object* v_fst_1414_; lean_object* v_snd_1415_; uint8_t v___x_1416_; uint8_t v___x_1417_; uint8_t v___x_1418_; lean_object* v___y_1419_; uint8_t v___y_1420_; 
v_fst_1414_ = lean_ctor_get(v___y_1412_, 0);
lean_inc(v_fst_1414_);
v_snd_1415_ = lean_ctor_get(v___y_1412_, 1);
lean_inc(v_snd_1415_);
lean_dec(v___y_1412_);
v___x_1416_ = 0;
v___x_1417_ = 1;
v___x_1418_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_1386_, v_fst_1414_, v___x_1416_, v_usedLetOnly_1383_, v___x_1416_, v___x_1417_, v___x_1418_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
v___y_1419_ = _res.v0;
v___y_1420_ = _res.v1;
}
lean_dec_ref(v_fvars_1386_);
if (v___y_1420_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1381_, v_post_1382_, v_usedLetOnly_1383_, v_skipConstInApp_1384_, v_skipInstances_1385_, v___y_1419_, v_a_1388_, v_snd_1415_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_);
}
else
{
uint8_t v_tag_1423_; 
lean_dec(v_snd_1415_);
lean_dec_ref(v_post_1382_);
lean_dec_ref(v_pre_1381_);
v_tag_1423_ = 1;
struct lean_results_1 _res = {v___y_1419_, v_tag_1423_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1386_);
lean_dec_ref(v_post_1382_);
lean_dec_ref(v_pre_1381_);
struct lean_results_1 _res = {v___y_1412_, v___y_1413_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0(lean_object* v_fvars_1424_, lean_object* v_pre_1425_, lean_object* v_post_1426_, uint8_t v_usedLetOnly_1427_, uint8_t v_skipConstInApp_1428_, uint8_t v_skipInstances_1429_, lean_object* v_body_1430_, lean_object* v_x_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v___x_1439_; 
v___x_1439_ = lean_array_push(v_fvars_1424_, v_x_1431_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16(v_pre_1425_, v_post_1426_, v_usedLetOnly_1427_, v_skipConstInApp_1428_, v_skipInstances_1429_, v___x_1439_, v_body_1430_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0___boxed(lean_object* v_fvars_1442_, lean_object* v_pre_1443_, lean_object* v_post_1444_, lean_object* v_usedLetOnly_1445_, lean_object* v_skipConstInApp_1446_, lean_object* v_skipInstances_1447_, lean_object* v_body_1448_, lean_object* v_x_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
uint8_t v_usedLetOnly_boxed_1457_; uint8_t v_skipConstInApp_boxed_1458_; uint8_t v_skipInstances_boxed_1459_; lean_object* v_res_1460_; 
v_usedLetOnly_boxed_1457_ = lean_unbox(v_usedLetOnly_1445_);
v_skipConstInApp_boxed_1458_ = lean_unbox(v_skipConstInApp_1446_);
v_skipInstances_boxed_1459_ = lean_unbox(v_skipInstances_1447_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0(v_fvars_1442_, v_pre_1443_, v_post_1444_, v_usedLetOnly_boxed_1457_, v_skipConstInApp_boxed_1458_, v_skipInstances_boxed_1459_, v_body_1448_, v_x_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
v_res_1460_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1460_, 0, _res.v0);
}
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1450_);
return v_res_1460_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16(lean_object* v_pre_1461_, lean_object* v_post_1462_, uint8_t v_usedLetOnly_1463_, uint8_t v_skipConstInApp_1464_, uint8_t v_skipInstances_1465_, lean_object* v_fvars_1466_, lean_object* v_e_1467_, lean_object* v_a_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
if (lean_ptr_tag(v_e_1467_) == 8)
{
lean_object* v_declName_1475_; lean_object* v_type_1476_; lean_object* v_value_1477_; lean_object* v_body_1478_; uint8_t v_nondep_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___f_1483_; lean_object* v___x_1484_; lean_object* v___y_1485_; uint8_t v___y_1486_; 
v_declName_1475_ = lean_ctor_get(v_e_1467_, 0);
lean_inc(v_declName_1475_);
v_type_1476_ = lean_ctor_get(v_e_1467_, 1);
lean_inc_ref(v_type_1476_);
v_value_1477_ = lean_ctor_get(v_e_1467_, 2);
lean_inc_ref(v_value_1477_);
v_body_1478_ = lean_ctor_get(v_e_1467_, 3);
lean_inc_ref(v_body_1478_);
v_nondep_1479_ = lean_ctor_get_uint8(v_e_1467_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_1467_, 4);
v___x_1480_ = lean_box(v_usedLetOnly_1463_);
v___x_1481_ = lean_box(v_skipConstInApp_1464_);
v___x_1482_ = lean_box(v_skipInstances_1465_);
lean_inc_ref_n(v_post_1462_, 2);
lean_inc_ref_n(v_pre_1461_, 2);
lean_inc_ref(v_fvars_1466_);
v___f_1483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___lam__0___boxed), 15, 7);
lean_closure_set(v___f_1483_, 0, v_fvars_1466_);
lean_closure_set(v___f_1483_, 1, v_pre_1461_);
lean_closure_set(v___f_1483_, 2, v_post_1462_);
lean_closure_set(v___f_1483_, 3, v___x_1480_);
lean_closure_set(v___f_1483_, 4, v___x_1481_);
lean_closure_set(v___f_1483_, 5, v___x_1482_);
lean_closure_set(v___f_1483_, 6, v_body_1478_);
v___x_1484_ = lean_expr_instantiate_rev(v_type_1476_, v_fvars_1466_);
lean_dec_ref(v_type_1476_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1461_, v_post_1462_, v_usedLetOnly_1463_, v_skipConstInApp_1464_, v_skipInstances_1465_, v___x_1484_, v_a_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
lean_object* v_fst_1487_; lean_object* v_snd_1488_; lean_object* v___x_1489_; lean_object* v___y_1490_; uint8_t v___y_1491_; 
v_fst_1487_ = lean_ctor_get(v___y_1485_, 0);
lean_inc(v_fst_1487_);
v_snd_1488_ = lean_ctor_get(v___y_1485_, 1);
lean_inc(v_snd_1488_);
lean_dec(v___y_1485_);
v___x_1489_ = lean_expr_instantiate_rev(v_value_1477_, v_fvars_1466_);
lean_dec_ref(v_fvars_1466_);
lean_dec_ref(v_value_1477_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1461_, v_post_1462_, v_usedLetOnly_1463_, v_skipConstInApp_1464_, v_skipInstances_1465_, v___x_1489_, v_a_1468_, v_snd_1488_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v___y_1490_ = _res.v0;
v___y_1491_ = _res.v1;
}
if (v___y_1491_ == 0)
{
lean_object* v_fst_1492_; lean_object* v_snd_1493_; uint8_t v___x_1494_; 
v_fst_1492_ = lean_ctor_get(v___y_1490_, 0);
lean_inc(v_fst_1492_);
v_snd_1493_ = lean_ctor_get(v___y_1490_, 1);
lean_inc(v_snd_1493_);
lean_dec(v___y_1490_);
v___x_1494_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg(v_declName_1475_, v_fst_1487_, v_fst_1492_, v___f_1483_, v_nondep_1479_, v___x_1494_, v_a_1468_, v_snd_1493_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
}
else
{
lean_dec(v_fst_1487_);
lean_dec_ref(v___f_1483_);
lean_dec(v_declName_1475_);
struct lean_results_1 _res = {v___y_1490_, v___y_1491_};
return _res;
}
}
else
{
lean_dec_ref(v___f_1483_);
lean_dec_ref(v_value_1477_);
lean_dec(v_declName_1475_);
lean_dec_ref(v_fvars_1466_);
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
struct lean_results_1 _res = {v___y_1485_, v___y_1486_};
return _res;
}
}
else
{
lean_object* v___x_1497_; lean_object* v___y_1498_; uint8_t v___y_1499_; 
v___x_1497_ = lean_expr_instantiate_rev(v_e_1467_, v_fvars_1466_);
lean_dec_ref(v_e_1467_);
lean_inc_ref(v_post_1462_);
lean_inc_ref(v_pre_1461_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1461_, v_post_1462_, v_usedLetOnly_1463_, v_skipConstInApp_1464_, v_skipInstances_1465_, v___x_1497_, v_a_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v___y_1498_ = _res.v0;
v___y_1499_ = _res.v1;
}
if (v___y_1499_ == 0)
{
lean_object* v_fst_1500_; lean_object* v_snd_1501_; uint8_t v___x_1502_; uint8_t v___x_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_fst_1500_ = lean_ctor_get(v___y_1498_, 0);
lean_inc(v_fst_1500_);
v_snd_1501_ = lean_ctor_get(v___y_1498_, 1);
lean_inc(v_snd_1501_);
lean_dec(v___y_1498_);
v___x_1502_ = 0;
v___x_1503_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_1466_, v_fst_1500_, v_usedLetOnly_1463_, v___x_1502_, v___x_1503_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
lean_dec_ref(v_fvars_1466_);
if (v___y_1505_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1461_, v_post_1462_, v_usedLetOnly_1463_, v_skipConstInApp_1464_, v_skipInstances_1465_, v___y_1504_, v_a_1468_, v_snd_1501_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
}
else
{
uint8_t v_tag_1508_; 
lean_dec(v_snd_1501_);
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
v_tag_1508_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1508_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1466_);
lean_dec_ref(v_post_1462_);
lean_dec_ref(v_pre_1461_);
struct lean_results_1 _res = {v___y_1498_, v___y_1499_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1(uint8_t v_skipInstances_1509_, lean_object* v_pre_1510_, lean_object* v_post_1511_, uint8_t v_usedLetOnly_1512_, uint8_t v_skipConstInApp_1513_, lean_object* v___x_1514_, lean_object* v_e_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_){
_start:
{
lean_object* v___y_1524_; lean_object* v_f_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1552_; uint8_t v___y_1553_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1514_, v___y_1520_, v___y_1521_);
v___y_1552_ = _res.v0;
v___y_1553_ = _res.v1;
}
if (v___y_1553_ == 0)
{
lean_object* v___x_1554_; 
lean_dec(v___y_1552_);
lean_inc_ref(v_pre_1510_);
lean_inc(v___y_1521_);
lean_inc_ref(v___y_1520_);
lean_inc(v___y_1519_);
lean_inc_ref(v___y_1518_);
lean_inc_ref(v_e_1515_);
v___x_1554_ = lean_apply_7(v_pre_1510_, v_e_1515_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, lean_box(0));
if (lean_ptr_tag(v___x_1554_) == 0)
{
lean_object* v_a_1555_; lean_object* v_fst_1556_; lean_object* v_snd_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1631_; 
v_a_1555_ = lean_ctor_get(v___x_1554_, 0);
lean_inc(v_a_1555_);
lean_dec_ref_known(v___x_1554_, 1);
v_fst_1556_ = lean_ctor_get(v_a_1555_, 0);
v_snd_1557_ = lean_ctor_get(v_a_1555_, 1);
v_isSharedCheck_1631_ = !lean_is_exclusive(v_a_1555_);
if (v_isSharedCheck_1631_ == 0)
{
v___x_1559_ = v_a_1555_;
v_isShared_1560_ = v_isSharedCheck_1631_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_snd_1557_);
lean_inc(v_fst_1556_);
lean_dec(v_a_1555_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1631_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v_f_1570_; lean_object* v_args_1571_; lean_object* v___y_1572_; lean_object* v___y_1575_; 
switch(lean_obj_tag(v_fst_1556_))
{
case 0:
{
lean_object* v_e_1621_; lean_object* v___x_1623_; 
lean_dec_ref(v_e_1515_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_e_1621_ = lean_ctor_get(v_fst_1556_, 0);
lean_inc_ref(v_e_1621_);
lean_dec_ref_known(v_fst_1556_, 1);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 0, v_e_1621_);
v___x_1623_ = v___x_1559_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1625_; 
v_reuseFailAlloc_1625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1625_, 0, v_e_1621_);
lean_ctor_set(v_reuseFailAlloc_1625_, 1, v_snd_1557_);
v___x_1623_ = v_reuseFailAlloc_1625_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
uint8_t v_tag_1624_; 
v_tag_1624_ = 0;
struct lean_results_1 _res = {v___x_1623_, v_tag_1624_};
return _res;
}
}
case 1:
{
lean_object* v_e_1626_; 
lean_del_object(v___x_1559_);
lean_dec_ref(v_e_1515_);
v_e_1626_ = lean_ctor_get(v_fst_1556_, 0);
lean_inc_ref(v_e_1626_);
lean_dec_ref_known(v_fst_1556_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v_e_1626_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
case 2:
{
lean_object* v_e_x3f_1629_; 
lean_del_object(v___x_1559_);
v_e_x3f_1629_ = lean_ctor_get(v_fst_1556_, 0);
lean_inc(v_e_x3f_1629_);
lean_dec_ref_known(v_fst_1556_, 1);
if (!lean_is_scalar(v_e_x3f_1629_))
{
lean_object* v_val_1630_; 
lean_dec_ref(v_e_1515_);
v_val_1630_ = lean_ctor_get(v_e_x3f_1629_, 0);
lean_inc(v_val_1630_);
lean_dec_ref_known(v_e_x3f_1629_, 1);
v___y_1575_ = v_val_1630_;
goto v___jp_1574_;
}
else
{
v___y_1575_ = v_e_1515_;
goto v___jp_1574_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1561_:
{
lean_object* v___y_1565_; uint8_t v___y_1566_; 
lean_inc_ref(v_post_1511_);
lean_inc_ref(v_pre_1510_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___y_1564_, v___y_1562_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1565_ = _res.v0;
v___y_1566_ = _res.v1;
}
if (v___y_1566_ == 0)
{
lean_object* v_fst_1567_; lean_object* v_snd_1568_; 
v_fst_1567_ = lean_ctor_get(v___y_1565_, 0);
lean_inc(v_fst_1567_);
v_snd_1568_ = lean_ctor_get(v___y_1565_, 1);
lean_inc(v_snd_1568_);
lean_dec(v___y_1565_);
v___y_1524_ = v___y_1563_;
v_f_1525_ = v_fst_1567_;
v___y_1526_ = v___y_1562_;
v___y_1527_ = v_snd_1568_;
goto v___jp_1523_;
}
else
{
lean_dec_ref(v___y_1563_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
struct lean_results_1 _res = {v___y_1565_, v___y_1566_};
return _res;
}
}
v___jp_1569_:
{
if (v_skipConstInApp_1513_ == 0)
{
v___y_1562_ = v___y_1572_;
v___y_1563_ = v_args_1571_;
v___y_1564_ = v_f_1570_;
goto v___jp_1561_;
}
else
{
uint8_t v___x_1573_; 
v___x_1573_ = l_Lean_Expr_isConst(v_f_1570_);
if (v___x_1573_ == 0)
{
v___y_1562_ = v___y_1572_;
v___y_1563_ = v_args_1571_;
v___y_1564_ = v_f_1570_;
goto v___jp_1561_;
}
else
{
v___y_1524_ = v_args_1571_;
v_f_1525_ = v_f_1570_;
v___y_1526_ = v___y_1572_;
v___y_1527_ = v_snd_1557_;
goto v___jp_1523_;
}
}
}
v___jp_1574_:
{
switch(lean_ptr_tag(v___y_1575_))
{
case 7:
{
lean_object* v___x_1576_; 
v___x_1576_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__4));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1576_, v___y_1575_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
case 6:
{
lean_object* v___x_1579_; 
v___x_1579_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__4));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1579_, v___y_1575_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
case 8:
{
lean_object* v___x_1582_; 
v___x_1582_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__4));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1582_, v___y_1575_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
case 5:
{
lean_object* v___x_1585_; uint8_t v___x_1586_; 
v___x_1585_ = l_Lean_Expr_getAppFn(v___y_1575_);
v___x_1586_ = l_Lean_Expr_isApp(v___y_1575_);
if (v___x_1586_ == 0)
{
lean_object* v___x_1587_; 
lean_dec_ref_known(v___y_1575_, 2);
v___x_1587_ = ((lean_object*)(l_Lean_Meta_expandCoe___lam__1___closed__4));
v_f_1570_ = v___x_1585_;
v_args_1571_ = v___x_1587_;
v___y_1572_ = v___y_1516_;
goto v___jp_1569_;
}
else
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = l_Lean_Expr_getAppNumArgs(v___y_1575_);
v___x_1589_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1588_, v___y_1575_);
lean_dec_ref_known(v___y_1575_, 2);
lean_dec(v___x_1588_);
v_f_1570_ = v___x_1585_;
v_args_1571_ = v___x_1589_;
v___y_1572_ = v___y_1516_;
goto v___jp_1569_;
}
}
case 10:
{
lean_object* v_data_1590_; lean_object* v_expr_1591_; lean_object* v___y_1592_; uint8_t v___y_1593_; 
v_data_1590_ = lean_ctor_get(v___y_1575_, 0);
v_expr_1591_ = lean_ctor_get(v___y_1575_, 1);
lean_inc_ref(v_expr_1591_);
lean_inc_ref(v_post_1511_);
lean_inc_ref(v_pre_1510_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v_expr_1591_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v_fst_1594_; lean_object* v_snd_1595_; size_t v___x_1596_; size_t v___x_1597_; uint8_t v___x_1598_; 
v_fst_1594_ = lean_ctor_get(v___y_1592_, 0);
lean_inc(v_fst_1594_);
v_snd_1595_ = lean_ctor_get(v___y_1592_, 1);
lean_inc(v_snd_1595_);
lean_dec(v___y_1592_);
v___x_1596_ = lean_ptr_addr(v_expr_1591_);
v___x_1597_ = lean_ptr_addr(v_fst_1594_);
v___x_1598_ = lean_usize_dec_eq(v___x_1596_, v___x_1597_);
if (v___x_1598_ == 0)
{
lean_object* v___x_1599_; 
lean_inc(v_data_1590_);
lean_dec_ref_known(v___y_1575_, 2);
v___x_1599_ = l_Lean_Expr_mdata___override(v_data_1590_, v_fst_1594_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1599_, v___y_1516_, v_snd_1595_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
else
{
lean_dec(v_fst_1594_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___y_1575_, v___y_1516_, v_snd_1595_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
}
else
{
lean_dec_ref_known(v___y_1575_, 2);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
struct lean_results_1 _res = {v___y_1592_, v___y_1593_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1604_; lean_object* v_idx_1605_; lean_object* v_struct_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v_typeName_1604_ = lean_ctor_get(v___y_1575_, 0);
v_idx_1605_ = lean_ctor_get(v___y_1575_, 1);
v_struct_1606_ = lean_ctor_get(v___y_1575_, 2);
lean_inc_ref(v_struct_1606_);
lean_inc_ref(v_post_1511_);
lean_inc_ref(v_pre_1510_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v_struct_1606_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
lean_object* v_fst_1609_; lean_object* v_snd_1610_; size_t v___x_1611_; size_t v___x_1612_; uint8_t v___x_1613_; 
v_fst_1609_ = lean_ctor_get(v___y_1607_, 0);
lean_inc(v_fst_1609_);
v_snd_1610_ = lean_ctor_get(v___y_1607_, 1);
lean_inc(v_snd_1610_);
lean_dec(v___y_1607_);
v___x_1611_ = lean_ptr_addr(v_struct_1606_);
v___x_1612_ = lean_ptr_addr(v_fst_1609_);
v___x_1613_ = lean_usize_dec_eq(v___x_1611_, v___x_1612_);
if (v___x_1613_ == 0)
{
lean_object* v___x_1614_; 
lean_inc(v_idx_1605_);
lean_inc(v_typeName_1604_);
lean_dec_ref_known(v___y_1575_, 3);
v___x_1614_ = l_Lean_Expr_proj___override(v_typeName_1604_, v_idx_1605_, v_fst_1609_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1614_, v___y_1516_, v_snd_1610_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
else
{
lean_dec(v_fst_1609_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___y_1575_, v___y_1516_, v_snd_1610_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
}
else
{
lean_dec_ref_known(v___y_1575_, 3);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
struct lean_results_1 _res = {v___y_1607_, v___y_1608_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___y_1575_, v___y_1516_, v_snd_1557_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
}
}
}
}
else
{
lean_object* v_a_1632_; uint8_t v_tag_1633_; 
lean_dec_ref(v_e_1515_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_a_1632_ = lean_ctor_get(v___x_1554_, 0);
lean_inc(v_a_1632_);
lean_dec_ref_known(v___x_1554_, 1);
v_tag_1633_ = 1;
struct lean_results_1 _res = {v_a_1632_, v_tag_1633_};
return _res;
}
}
else
{
uint8_t v_tag_1634_; 
lean_dec(v___y_1517_);
lean_dec_ref(v_e_1515_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_tag_1634_ = 1;
struct lean_results_1 _res = {v___y_1552_, v_tag_1634_};
return _res;
}
v___jp_1523_:
{
if (v_skipInstances_1509_ == 0)
{
size_t v_sz_1528_; size_t v___x_1529_; lean_object* v___y_1530_; uint8_t v___y_1531_; 
v_sz_1528_ = lean_array_size(v___y_1524_);
v___x_1529_ = ((size_t)0ULL);
lean_inc_ref(v_post_1511_);
lean_inc_ref(v_pre_1510_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v_sz_1528_, v___x_1529_, v___y_1524_, v___y_1526_, v___y_1527_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1530_ = _res.v0;
v___y_1531_ = _res.v1;
}
if (v___y_1531_ == 0)
{
lean_object* v_fst_1532_; lean_object* v_snd_1533_; lean_object* v___x_1534_; 
v_fst_1532_ = lean_ctor_get(v___y_1530_, 0);
lean_inc(v_fst_1532_);
v_snd_1533_ = lean_ctor_get(v___y_1530_, 1);
lean_inc(v_snd_1533_);
lean_dec(v___y_1530_);
v___x_1534_ = l_Lean_mkAppN(v_f_1525_, v_fst_1532_);
lean_dec(v_fst_1532_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1534_, v___y_1526_, v_snd_1533_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
else
{
uint8_t v_tag_1537_; 
lean_dec_ref(v_f_1525_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_tag_1537_ = 1;
struct lean_results_1 _res = {v___y_1530_, v_tag_1537_};
return _res;
}
}
else
{
lean_object* v___x_1538_; lean_object* v___y_1539_; uint8_t v___y_1540_; 
v___x_1538_ = lean_array_get_size(v___y_1524_);
lean_inc_ref(v_f_1525_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_1525_, v___x_1538_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1539_ = _res.v0;
v___y_1540_ = _res.v1;
}
if (v___y_1540_ == 0)
{
lean_object* v_paramInfo_1541_; lean_object* v___x_1542_; lean_object* v___y_1543_; uint8_t v___y_1544_; 
v_paramInfo_1541_ = lean_ctor_get(v___y_1539_, 0);
lean_inc_ref(v_paramInfo_1541_);
lean_dec(v___y_1539_);
v___x_1542_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_1511_);
lean_inc_ref(v_pre_1510_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg(v___x_1538_, v_paramInfo_1541_, v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1542_, v___y_1524_, v___y_1526_, v___y_1527_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
v___y_1543_ = _res.v0;
v___y_1544_ = _res.v1;
}
lean_dec_ref(v_paramInfo_1541_);
if (v___y_1544_ == 0)
{
lean_object* v_fst_1545_; lean_object* v_snd_1546_; lean_object* v___x_1547_; 
v_fst_1545_ = lean_ctor_get(v___y_1543_, 0);
lean_inc(v_fst_1545_);
v_snd_1546_ = lean_ctor_get(v___y_1543_, 1);
lean_inc(v_snd_1546_);
lean_dec(v___y_1543_);
v___x_1547_ = l_Lean_mkAppN(v_f_1525_, v_fst_1545_);
lean_dec(v_fst_1545_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1510_, v_post_1511_, v_usedLetOnly_1512_, v_skipConstInApp_1513_, v_skipInstances_1509_, v___x_1547_, v___y_1526_, v_snd_1546_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_);
}
else
{
uint8_t v_tag_1550_; 
lean_dec_ref(v_f_1525_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_tag_1550_ = 1;
struct lean_results_1 _res = {v___y_1543_, v_tag_1550_};
return _res;
}
}
else
{
uint8_t v_tag_1551_; 
lean_dec(v___y_1527_);
lean_dec_ref(v_f_1525_);
lean_dec_ref(v___y_1524_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v___y_1539_, v_tag_1551_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1___boxed(lean_object* v_skipInstances_1635_, lean_object* v_pre_1636_, lean_object* v_post_1637_, lean_object* v_usedLetOnly_1638_, lean_object* v_skipConstInApp_1639_, lean_object* v___x_1640_, lean_object* v_e_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
uint8_t v_skipInstances_boxed_1649_; uint8_t v_usedLetOnly_boxed_1650_; uint8_t v_skipConstInApp_boxed_1651_; lean_object* v_res_1652_; 
v_skipInstances_boxed_1649_ = lean_unbox(v_skipInstances_1635_);
v_usedLetOnly_boxed_1650_ = lean_unbox(v_usedLetOnly_1638_);
v_skipConstInApp_boxed_1651_ = lean_unbox(v_skipConstInApp_1639_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1(v_skipInstances_boxed_1649_, v_pre_1636_, v_post_1637_, v_usedLetOnly_boxed_1650_, v_skipConstInApp_boxed_1651_, v___x_1640_, v_e_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
v_res_1652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1652_, 0, _res.v0);
}
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1642_);
return v_res_1652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(lean_object* v_pre_1653_, lean_object* v_post_1654_, uint8_t v_usedLetOnly_1655_, uint8_t v_skipConstInApp_1656_, uint8_t v_skipInstances_1657_, lean_object* v_e_1658_, lean_object* v_a_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_){
_start:
{
lean_object* v___x_1666_; lean_object* v___y_1667_; uint8_t v___y_1668_; 
lean_inc(v_a_1659_);
v___x_1666_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1666_, 0, lean_box(0));
lean_closure_set(v___x_1666_, 1, lean_box(0));
lean_closure_set(v___x_1666_, 2, v_a_1659_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0(lean_box(0), v___x_1666_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v___y_1667_ = _res.v0;
v___y_1668_ = _res.v1;
}
if (v___y_1668_ == 0)
{
lean_object* v_fst_1669_; lean_object* v_snd_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1703_; 
v_fst_1669_ = lean_ctor_get(v___y_1667_, 0);
v_snd_1670_ = lean_ctor_get(v___y_1667_, 1);
v_isSharedCheck_1703_ = !lean_is_exclusive(v___y_1667_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1672_ = v___y_1667_;
v_isShared_1673_ = v_isSharedCheck_1703_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_snd_1670_);
lean_inc(v_fst_1669_);
lean_dec(v___y_1667_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1703_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1674_; 
v___x_1674_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg(v_fst_1669_, v_e_1658_);
lean_dec(v_fst_1669_);
if (!lean_is_scalar(v___x_1674_))
{
lean_object* v_val_1698_; lean_object* v___x_1700_; 
lean_dec_ref(v_e_1658_);
lean_dec_ref(v_post_1654_);
lean_dec_ref(v_pre_1653_);
v_val_1698_ = lean_ctor_get(v___x_1674_, 0);
lean_inc(v_val_1698_);
lean_dec_ref_known(v___x_1674_, 1);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 0, v_val_1698_);
v___x_1700_ = v___x_1672_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_val_1698_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_snd_1670_);
v___x_1700_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
uint8_t v_tag_1701_; 
v_tag_1701_ = 0;
struct lean_results_1 _res = {v___x_1700_, v_tag_1701_};
return _res;
}
}
else
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___f_1679_; lean_object* v___y_1680_; uint8_t v___y_1681_; 
lean_del_object(v___x_1672_);
v___x_1675_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___closed__0));
v___x_1676_ = lean_box(v_skipInstances_1657_);
v___x_1677_ = lean_box(v_usedLetOnly_1655_);
v___x_1678_ = lean_box(v_skipConstInApp_1656_);
lean_inc_ref(v_e_1658_);
v___f_1679_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__1___boxed), 14, 7);
lean_closure_set(v___f_1679_, 0, v___x_1676_);
lean_closure_set(v___f_1679_, 1, v_pre_1653_);
lean_closure_set(v___f_1679_, 2, v_post_1654_);
lean_closure_set(v___f_1679_, 3, v___x_1677_);
lean_closure_set(v___f_1679_, 4, v___x_1678_);
lean_closure_set(v___f_1679_, 5, v___x_1675_);
lean_closure_set(v___f_1679_, 6, v_e_1658_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg(v___f_1679_, v_a_1659_, v_snd_1670_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v___y_1680_ = _res.v0;
v___y_1681_ = _res.v1;
}
if (v___y_1681_ == 0)
{
lean_object* v_fst_1682_; lean_object* v_snd_1683_; lean_object* v___f_1684_; lean_object* v___y_1685_; uint8_t v___y_1686_; 
v_fst_1682_ = lean_ctor_get(v___y_1680_, 0);
lean_inc_n(v_fst_1682_, 2);
v_snd_1683_ = lean_ctor_get(v___y_1680_, 1);
lean_inc(v_snd_1683_);
lean_dec(v___y_1680_);
lean_inc(v_a_1659_);
v___f_1684_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1684_, 0, v_a_1659_);
lean_closure_set(v___f_1684_, 1, v_e_1658_);
lean_closure_set(v___f_1684_, 2, v_fst_1682_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___lam__0(lean_box(0), v___f_1684_, v_snd_1683_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
if (v___y_1686_ == 0)
{
lean_object* v_snd_1687_; lean_object* v___x_1689_; uint8_t v_isShared_1690_; uint8_t v_isSharedCheck_1695_; 
v_snd_1687_ = lean_ctor_get(v___y_1685_, 1);
v_isSharedCheck_1695_ = !lean_is_exclusive(v___y_1685_);
if (v_isSharedCheck_1695_ == 0)
{
lean_object* v_unused_1696_; 
v_unused_1696_ = lean_ctor_get(v___y_1685_, 0);
lean_dec(v_unused_1696_);
v___x_1689_ = v___y_1685_;
v_isShared_1690_ = v_isSharedCheck_1695_;
goto v_resetjp_1688_;
}
else
{
lean_inc(v_snd_1687_);
lean_dec(v___y_1685_);
v___x_1689_ = lean_box(0);
v_isShared_1690_ = v_isSharedCheck_1695_;
goto v_resetjp_1688_;
}
v_resetjp_1688_:
{
lean_object* v___x_1692_; 
if (v_isShared_1690_ == 0)
{
lean_ctor_set(v___x_1689_, 0, v_fst_1682_);
v___x_1692_ = v___x_1689_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1694_; 
v_reuseFailAlloc_1694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1694_, 0, v_fst_1682_);
lean_ctor_set(v_reuseFailAlloc_1694_, 1, v_snd_1687_);
v___x_1692_ = v_reuseFailAlloc_1694_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
uint8_t v_tag_1693_; 
v_tag_1693_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1693_};
return _res;
}
}
}
else
{
uint8_t v_tag_1697_; 
lean_dec(v_fst_1682_);
v_tag_1697_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1697_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1658_);
struct lean_results_1 _res = {v___y_1680_, v___y_1681_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1704_; 
lean_dec_ref(v_e_1658_);
lean_dec_ref(v_post_1654_);
lean_dec_ref(v_pre_1653_);
v_tag_1704_ = 1;
struct lean_results_1 _res = {v___y_1667_, v_tag_1704_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14(lean_object* v_pre_1705_, lean_object* v_post_1706_, uint8_t v_usedLetOnly_1707_, uint8_t v_skipConstInApp_1708_, uint8_t v_skipInstances_1709_, lean_object* v_fvars_1710_, lean_object* v_e_1711_, lean_object* v_a_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
if (lean_ptr_tag(v_e_1711_) == 7)
{
lean_object* v_binderName_1719_; lean_object* v_binderType_1720_; lean_object* v_body_1721_; uint8_t v_binderInfo_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___f_1726_; lean_object* v___x_1727_; lean_object* v___y_1728_; uint8_t v___y_1729_; 
v_binderName_1719_ = lean_ctor_get(v_e_1711_, 0);
lean_inc(v_binderName_1719_);
v_binderType_1720_ = lean_ctor_get(v_e_1711_, 1);
lean_inc_ref(v_binderType_1720_);
v_body_1721_ = lean_ctor_get(v_e_1711_, 2);
lean_inc_ref(v_body_1721_);
v_binderInfo_1722_ = lean_ctor_get_uint8(v_e_1711_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_1711_, 3);
v___x_1723_ = lean_box(v_usedLetOnly_1707_);
v___x_1724_ = lean_box(v_skipConstInApp_1708_);
v___x_1725_ = lean_box(v_skipInstances_1709_);
lean_inc_ref(v_post_1706_);
lean_inc_ref(v_pre_1705_);
lean_inc_ref(v_fvars_1710_);
v___f_1726_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0___boxed), 15, 7);
lean_closure_set(v___f_1726_, 0, v_fvars_1710_);
lean_closure_set(v___f_1726_, 1, v_pre_1705_);
lean_closure_set(v___f_1726_, 2, v_post_1706_);
lean_closure_set(v___f_1726_, 3, v___x_1723_);
lean_closure_set(v___f_1726_, 4, v___x_1724_);
lean_closure_set(v___f_1726_, 5, v___x_1725_);
lean_closure_set(v___f_1726_, 6, v_body_1721_);
v___x_1727_ = lean_expr_instantiate_rev(v_binderType_1720_, v_fvars_1710_);
lean_dec_ref(v_fvars_1710_);
lean_dec_ref(v_binderType_1720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1705_, v_post_1706_, v_usedLetOnly_1707_, v_skipConstInApp_1708_, v_skipInstances_1709_, v___x_1727_, v_a_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
lean_object* v_fst_1730_; lean_object* v_snd_1731_; uint8_t v___x_1732_; 
v_fst_1730_ = lean_ctor_get(v___y_1728_, 0);
lean_inc(v_fst_1730_);
v_snd_1731_ = lean_ctor_get(v___y_1728_, 1);
lean_inc(v_snd_1731_);
lean_dec(v___y_1728_);
v___x_1732_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(v_binderName_1719_, v_binderInfo_1722_, v_fst_1730_, v___f_1726_, v___x_1732_, v_a_1712_, v_snd_1731_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
}
else
{
lean_dec_ref(v___f_1726_);
lean_dec(v_binderName_1719_);
struct lean_results_1 _res = {v___y_1728_, v___y_1729_};
return _res;
}
}
else
{
lean_object* v___x_1735_; lean_object* v___y_1736_; uint8_t v___y_1737_; 
v___x_1735_ = lean_expr_instantiate_rev(v_e_1711_, v_fvars_1710_);
lean_dec_ref(v_e_1711_);
lean_inc_ref(v_post_1706_);
lean_inc_ref(v_pre_1705_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1705_, v_post_1706_, v_usedLetOnly_1707_, v_skipConstInApp_1708_, v_skipInstances_1709_, v___x_1735_, v_a_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
v___y_1736_ = _res.v0;
v___y_1737_ = _res.v1;
}
if (v___y_1737_ == 0)
{
lean_object* v_fst_1738_; lean_object* v_snd_1739_; uint8_t v___x_1740_; uint8_t v___x_1741_; uint8_t v___x_1742_; lean_object* v___y_1743_; uint8_t v___y_1744_; 
v_fst_1738_ = lean_ctor_get(v___y_1736_, 0);
lean_inc(v_fst_1738_);
v_snd_1739_ = lean_ctor_get(v___y_1736_, 1);
lean_inc(v_snd_1739_);
lean_dec(v___y_1736_);
v___x_1740_ = 0;
v___x_1741_ = 1;
v___x_1742_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_1710_, v_fst_1738_, v___x_1740_, v_usedLetOnly_1707_, v___x_1741_, v___x_1742_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
v___y_1743_ = _res.v0;
v___y_1744_ = _res.v1;
}
lean_dec_ref(v_fvars_1710_);
if (v___y_1744_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1705_, v_post_1706_, v_usedLetOnly_1707_, v_skipConstInApp_1708_, v_skipInstances_1709_, v___y_1743_, v_a_1712_, v_snd_1739_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
}
else
{
uint8_t v_tag_1747_; 
lean_dec(v_snd_1739_);
lean_dec_ref(v_post_1706_);
lean_dec_ref(v_pre_1705_);
v_tag_1747_ = 1;
struct lean_results_1 _res = {v___y_1743_, v_tag_1747_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_1710_);
lean_dec_ref(v_post_1706_);
lean_dec_ref(v_pre_1705_);
struct lean_results_1 _res = {v___y_1736_, v___y_1737_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___lam__0(lean_object* v_fvars_1748_, lean_object* v_pre_1749_, lean_object* v_post_1750_, uint8_t v_usedLetOnly_1751_, uint8_t v_skipConstInApp_1752_, uint8_t v_skipInstances_1753_, lean_object* v_body_1754_, lean_object* v_x_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_){
_start:
{
lean_object* v___x_1763_; 
v___x_1763_ = lean_array_push(v_fvars_1748_, v_x_1755_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14(v_pre_1749_, v_post_1750_, v_usedLetOnly_1751_, v_skipConstInApp_1752_, v_skipInstances_1753_, v___x_1763_, v_body_1754_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11___boxed(lean_object* v_pre_1766_, lean_object* v_post_1767_, lean_object* v_usedLetOnly_1768_, lean_object* v_skipConstInApp_1769_, lean_object* v_skipInstances_1770_, lean_object* v_sz_1771_, lean_object* v_i_1772_, lean_object* v_bs_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_){
_start:
{
uint8_t v_usedLetOnly_boxed_1781_; uint8_t v_skipConstInApp_boxed_1782_; uint8_t v_skipInstances_boxed_1783_; size_t v_sz_boxed_1784_; size_t v_i_boxed_1785_; lean_object* v_res_1786_; 
v_usedLetOnly_boxed_1781_ = lean_unbox(v_usedLetOnly_1768_);
v_skipConstInApp_boxed_1782_ = lean_unbox(v_skipConstInApp_1769_);
v_skipInstances_boxed_1783_ = lean_unbox(v_skipInstances_1770_);
v_sz_boxed_1784_ = lean_unbox_usize(v_sz_1771_);
lean_dec(v_sz_1771_);
v_i_boxed_1785_ = lean_unbox_usize(v_i_1772_);
lean_dec(v_i_1772_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__11(v_pre_1766_, v_post_1767_, v_usedLetOnly_boxed_1781_, v_skipConstInApp_boxed_1782_, v_skipInstances_boxed_1783_, v_sz_boxed_1784_, v_i_boxed_1785_, v_bs_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
v_res_1786_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1786_, 0, _res.v0);
}
lean_dec(v___y_1779_);
lean_dec_ref(v___y_1778_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1774_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12___boxed(lean_object* v_pre_1787_, lean_object* v_post_1788_, lean_object* v_usedLetOnly_1789_, lean_object* v_skipConstInApp_1790_, lean_object* v_skipInstances_1791_, lean_object* v_e_1792_, lean_object* v_a_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_, lean_object* v___y_1798_, lean_object* v___y_1799_){
_start:
{
uint8_t v_usedLetOnly_boxed_1800_; uint8_t v_skipConstInApp_boxed_1801_; uint8_t v_skipInstances_boxed_1802_; lean_object* v_res_1803_; 
v_usedLetOnly_boxed_1800_ = lean_unbox(v_usedLetOnly_1789_);
v_skipConstInApp_boxed_1801_ = lean_unbox(v_skipConstInApp_1790_);
v_skipInstances_boxed_1802_ = lean_unbox(v_skipInstances_1791_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__12(v_pre_1787_, v_post_1788_, v_usedLetOnly_boxed_1800_, v_skipConstInApp_boxed_1801_, v_skipInstances_boxed_1802_, v_e_1792_, v_a_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v_a_1793_);
return v_res_1803_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14___boxed(lean_object* v_pre_1804_, lean_object* v_post_1805_, lean_object* v_usedLetOnly_1806_, lean_object* v_skipConstInApp_1807_, lean_object* v_skipInstances_1808_, lean_object* v_fvars_1809_, lean_object* v_e_1810_, lean_object* v_a_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
uint8_t v_usedLetOnly_boxed_1818_; uint8_t v_skipConstInApp_boxed_1819_; uint8_t v_skipInstances_boxed_1820_; lean_object* v_res_1821_; 
v_usedLetOnly_boxed_1818_ = lean_unbox(v_usedLetOnly_1806_);
v_skipConstInApp_boxed_1819_ = lean_unbox(v_skipConstInApp_1807_);
v_skipInstances_boxed_1820_ = lean_unbox(v_skipInstances_1808_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14(v_pre_1804_, v_post_1805_, v_usedLetOnly_boxed_1818_, v_skipConstInApp_boxed_1819_, v_skipInstances_boxed_1820_, v_fvars_1809_, v_e_1810_, v_a_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
lean_dec(v_a_1811_);
return v_res_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15___boxed(lean_object* v_pre_1822_, lean_object* v_post_1823_, lean_object* v_usedLetOnly_1824_, lean_object* v_skipConstInApp_1825_, lean_object* v_skipInstances_1826_, lean_object* v_fvars_1827_, lean_object* v_e_1828_, lean_object* v_a_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_){
_start:
{
uint8_t v_usedLetOnly_boxed_1836_; uint8_t v_skipConstInApp_boxed_1837_; uint8_t v_skipInstances_boxed_1838_; lean_object* v_res_1839_; 
v_usedLetOnly_boxed_1836_ = lean_unbox(v_usedLetOnly_1824_);
v_skipConstInApp_boxed_1837_ = lean_unbox(v_skipConstInApp_1825_);
v_skipInstances_boxed_1838_ = lean_unbox(v_skipInstances_1826_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__15(v_pre_1822_, v_post_1823_, v_usedLetOnly_boxed_1836_, v_skipConstInApp_boxed_1837_, v_skipInstances_boxed_1838_, v_fvars_1827_, v_e_1828_, v_a_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_);
v_res_1839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1839_, 0, _res.v0);
}
lean_dec(v___y_1834_);
lean_dec_ref(v___y_1833_);
lean_dec(v___y_1832_);
lean_dec_ref(v___y_1831_);
lean_dec(v_a_1829_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4___boxed(lean_object* v_pre_1840_, lean_object* v_post_1841_, lean_object* v_usedLetOnly_1842_, lean_object* v_skipConstInApp_1843_, lean_object* v_skipInstances_1844_, lean_object* v_e_1845_, lean_object* v_a_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_){
_start:
{
uint8_t v_usedLetOnly_boxed_1853_; uint8_t v_skipConstInApp_boxed_1854_; uint8_t v_skipInstances_boxed_1855_; lean_object* v_res_1856_; 
v_usedLetOnly_boxed_1853_ = lean_unbox(v_usedLetOnly_1842_);
v_skipConstInApp_boxed_1854_ = lean_unbox(v_skipConstInApp_1843_);
v_skipInstances_boxed_1855_ = lean_unbox(v_skipInstances_1844_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1840_, v_post_1841_, v_usedLetOnly_boxed_1853_, v_skipConstInApp_boxed_1854_, v_skipInstances_boxed_1855_, v_e_1845_, v_a_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v___y_1851_);
lean_dec_ref(v___y_1850_);
lean_dec(v___y_1849_);
lean_dec_ref(v___y_1848_);
lean_dec(v_a_1846_);
return v_res_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16___boxed(lean_object* v_pre_1857_, lean_object* v_post_1858_, lean_object* v_usedLetOnly_1859_, lean_object* v_skipConstInApp_1860_, lean_object* v_skipInstances_1861_, lean_object* v_fvars_1862_, lean_object* v_e_1863_, lean_object* v_a_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_){
_start:
{
uint8_t v_usedLetOnly_boxed_1871_; uint8_t v_skipConstInApp_boxed_1872_; uint8_t v_skipInstances_boxed_1873_; lean_object* v_res_1874_; 
v_usedLetOnly_boxed_1871_ = lean_unbox(v_usedLetOnly_1859_);
v_skipConstInApp_boxed_1872_ = lean_unbox(v_skipConstInApp_1860_);
v_skipInstances_boxed_1873_ = lean_unbox(v_skipInstances_1861_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16(v_pre_1857_, v_post_1858_, v_usedLetOnly_boxed_1871_, v_skipConstInApp_boxed_1872_, v_skipInstances_boxed_1873_, v_fvars_1862_, v_e_1863_, v_a_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v___y_1869_);
lean_dec_ref(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v_a_1864_);
return v_res_1874_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg___boxed(lean_object* v_upperBound_1875_, lean_object* v___x_1876_, lean_object* v_pre_1877_, lean_object* v_post_1878_, lean_object* v_usedLetOnly_1879_, lean_object* v_skipConstInApp_1880_, lean_object* v_skipInstances_1881_, lean_object* v_a_1882_, lean_object* v_b_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_){
_start:
{
uint8_t v_usedLetOnly_boxed_1891_; uint8_t v_skipConstInApp_boxed_1892_; uint8_t v_skipInstances_boxed_1893_; lean_object* v_res_1894_; 
v_usedLetOnly_boxed_1891_ = lean_unbox(v_usedLetOnly_1879_);
v_skipConstInApp_boxed_1892_ = lean_unbox(v_skipConstInApp_1880_);
v_skipInstances_boxed_1893_ = lean_unbox(v_skipInstances_1881_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg(v_upperBound_1875_, v___x_1876_, v_pre_1877_, v_post_1878_, v_usedLetOnly_boxed_1891_, v_skipConstInApp_boxed_1892_, v_skipInstances_boxed_1893_, v_a_1882_, v_b_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1884_);
lean_dec_ref(v___x_1876_);
lean_dec(v_upperBound_1875_);
return v_res_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0(lean_object* v_00_u03b1_1895_, lean_object* v_x_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_){
_start:
{
lean_object* v___x_1903_; lean_object* v___x_1904_; uint8_t v_tag_1905_; 
v___x_1903_ = lean_apply_1(v_x_1896_, lean_box(0));
v___x_1904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1904_, 0, v___x_1903_);
lean_ctor_set(v___x_1904_, 1, v___y_1897_);
v_tag_1905_ = 0;
struct lean_results_1 _res = {v___x_1904_, v_tag_1905_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0___boxed(lean_object* v_00_u03b1_1906_, lean_object* v_x_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_){
_start:
{
lean_object* v_res_1914_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0(v_00_u03b1_1906_, v_x_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_, v___y_1912_);
v_res_1914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1914_, 0, _res.v0);
}
lean_dec(v___y_1912_);
lean_dec_ref(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
return v_res_1914_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0(void){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v___x_1917_; 
v___x_1915_ = lean_box(0);
v___x_1916_ = lean_unsigned_to_nat(16u);
v___x_1917_ = lean_mk_array(v___x_1916_, v___x_1915_);
return v___x_1917_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1918_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0, &l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__0);
v___x_1919_ = lean_unsigned_to_nat(0u);
v___x_1920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v___x_1918_);
return v___x_1920_;
}
}
static lean_object* _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2(void){
_start:
{
lean_object* v___x_1921_; lean_object* v___x_1922_; 
v___x_1921_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1, &l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__1);
v___x_1922_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_1922_, 0, lean_box(0));
lean_closure_set(v___x_1922_, 1, lean_box(0));
lean_closure_set(v___x_1922_, 2, v___x_1921_);
return v___x_1922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1(lean_object* v_input_1923_, lean_object* v_pre_1924_, lean_object* v_post_1925_, uint8_t v_usedLetOnly_1926_, uint8_t v_skipConstInApp_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
uint8_t v___x_1934_; lean_object* v___x_1935_; lean_object* v___y_1936_; uint8_t v___y_1937_; lean_object* v_fst_1938_; lean_object* v_snd_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; 
v___x_1934_ = 0;
v___x_1935_ = lean_obj_once(&l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2, &l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2_once, _init_l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0(lean_box(0), v___x_1935_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1936_ = _res.v0;
v___y_1937_ = _res.v1;
}
v_fst_1938_ = lean_ctor_get(v___y_1936_, 0);
lean_inc(v_fst_1938_);
v_snd_1939_ = lean_ctor_get(v___y_1936_, 1);
lean_inc(v_snd_1939_);
lean_dec(v___y_1936_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4(v_pre_1924_, v_post_1925_, v_usedLetOnly_1926_, v_skipConstInApp_1927_, v___x_1934_, v_input_1923_, v_fst_1938_, v_snd_1939_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1940_ = _res.v0;
v___y_1941_ = _res.v1;
}
if (v___y_1941_ == 0)
{
lean_object* v_fst_1942_; lean_object* v_snd_1943_; lean_object* v___x_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; lean_object* v_snd_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1955_; 
v_fst_1942_ = lean_ctor_get(v___y_1940_, 0);
lean_inc(v_fst_1942_);
v_snd_1943_ = lean_ctor_get(v___y_1940_, 1);
lean_inc(v_snd_1943_);
lean_dec(v___y_1940_);
v___x_1944_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1944_, 0, lean_box(0));
lean_closure_set(v___x_1944_, 1, lean_box(0));
lean_closure_set(v___x_1944_, 2, v_fst_1938_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___lam__0(lean_box(0), v___x_1944_, v_snd_1943_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
v_snd_1947_ = lean_ctor_get(v___y_1945_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___y_1945_);
if (v_isSharedCheck_1955_ == 0)
{
lean_object* v_unused_1956_; 
v_unused_1956_ = lean_ctor_get(v___y_1945_, 0);
lean_dec(v_unused_1956_);
v___x_1949_ = v___y_1945_;
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_snd_1947_);
lean_dec(v___y_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 0, v_fst_1942_);
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v_fst_1942_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_snd_1947_);
v___x_1952_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
uint8_t v_tag_1953_; 
v_tag_1953_ = 0;
struct lean_results_1 _res = {v___x_1952_, v_tag_1953_};
return _res;
}
}
}
else
{
lean_dec(v_fst_1938_);
struct lean_results_1 _res = {v___y_1940_, v___y_1941_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1___boxed(lean_object* v_input_1957_, lean_object* v_pre_1958_, lean_object* v_post_1959_, lean_object* v_usedLetOnly_1960_, lean_object* v_skipConstInApp_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
uint8_t v_usedLetOnly_boxed_1968_; uint8_t v_skipConstInApp_boxed_1969_; lean_object* v_res_1970_; 
v_usedLetOnly_boxed_1968_ = lean_unbox(v_usedLetOnly_1960_);
v_skipConstInApp_boxed_1969_ = lean_unbox(v_skipConstInApp_1961_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1(v_input_1957_, v_pre_1958_, v_post_1959_, v_usedLetOnly_boxed_1968_, v_skipConstInApp_boxed_1969_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___y_1966_);
v_res_1970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1970_, 0, _res.v0);
}
lean_dec(v___y_1966_);
lean_dec_ref(v___y_1965_);
lean_dec(v___y_1964_);
lean_dec_ref(v___y_1963_);
return v_res_1970_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_expandCoe(lean_object* v_e_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_){
_start:
{
lean_object* v___y_1980_; lean_object* v___x_1985_; uint8_t v_transparency_1986_; lean_object* v___f_1987_; lean_object* v___f_1988_; uint8_t v___x_1989_; uint8_t v___x_1990_; lean_object* v___x_1991_; uint8_t v___x_1992_; 
v___x_1985_ = l_Lean_Meta_Context_config(v_a_1974_);
v_transparency_1986_ = lean_ctor_get_uint8(v___x_1985_, 9);
lean_dec_ref(v___x_1985_);
v___f_1987_ = ((lean_object*)(l_Lean_Meta_expandCoe___closed__0));
v___f_1988_ = ((lean_object*)(l_Lean_Meta_expandCoe___closed__1));
v___x_1989_ = 0;
v___x_1990_ = 3;
v___x_1991_ = lean_box(0);
v___x_1992_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1986_, v___x_1990_);
if (v___x_1992_ == 0)
{
lean_object* v_keyedConfig_1993_; uint8_t v_trackZetaDelta_1994_; lean_object* v_zetaDeltaSet_1995_; lean_object* v_lctx_1996_; lean_object* v_localInstances_1997_; lean_object* v_defEqCtx_x3f_1998_; lean_object* v_synthPendingDepth_1999_; lean_object* v_customCanUnfoldPredicate_x3f_2000_; uint8_t v_univApprox_2001_; uint8_t v_inTypeClassResolution_2002_; uint8_t v_cacheInferType_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; 
v_keyedConfig_1993_ = lean_ctor_get(v_a_1974_, 0);
v_trackZetaDelta_1994_ = lean_ctor_get_uint8(v_a_1974_, sizeof(void*)*7);
v_zetaDeltaSet_1995_ = lean_ctor_get(v_a_1974_, 1);
v_lctx_1996_ = lean_ctor_get(v_a_1974_, 2);
v_localInstances_1997_ = lean_ctor_get(v_a_1974_, 3);
v_defEqCtx_x3f_1998_ = lean_ctor_get(v_a_1974_, 4);
v_synthPendingDepth_1999_ = lean_ctor_get(v_a_1974_, 5);
v_customCanUnfoldPredicate_x3f_2000_ = lean_ctor_get(v_a_1974_, 6);
v_univApprox_2001_ = lean_ctor_get_uint8(v_a_1974_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2002_ = lean_ctor_get_uint8(v_a_1974_, sizeof(void*)*7 + 2);
v_cacheInferType_2003_ = lean_ctor_get_uint8(v_a_1974_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1993_);
v___x_2004_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1990_, v_keyedConfig_1993_);
lean_inc(v_customCanUnfoldPredicate_x3f_2000_);
lean_inc(v_synthPendingDepth_1999_);
lean_inc(v_defEqCtx_x3f_1998_);
lean_inc_ref(v_localInstances_1997_);
lean_inc_ref(v_lctx_1996_);
lean_inc(v_zetaDeltaSet_1995_);
v___x_2005_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
lean_ctor_set(v___x_2005_, 1, v_zetaDeltaSet_1995_);
lean_ctor_set(v___x_2005_, 2, v_lctx_1996_);
lean_ctor_set(v___x_2005_, 3, v_localInstances_1997_);
lean_ctor_set(v___x_2005_, 4, v_defEqCtx_x3f_1998_);
lean_ctor_set(v___x_2005_, 5, v_synthPendingDepth_1999_);
lean_ctor_set(v___x_2005_, 6, v_customCanUnfoldPredicate_x3f_2000_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*7, v_trackZetaDelta_1994_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*7 + 1, v_univApprox_2001_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2002_);
lean_ctor_set_uint8(v___x_2005_, sizeof(void*)*7 + 3, v_cacheInferType_2003_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1(v_e_1973_, v___f_1988_, v___f_1987_, v___x_1989_, v___x_1989_, v___x_1991_, v___x_2005_, v_a_1975_, v_a_1976_, v_a_1977_);
v___x_2006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2006_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2005_, 7);
v___y_1980_ = v___x_2006_;
goto v___jp_1979_;
}
else
{
lean_object* v___x_2007_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1(v_e_1973_, v___f_1988_, v___f_1987_, v___x_1989_, v___x_1989_, v___x_1991_, v_a_1974_, v_a_1975_, v_a_1976_, v_a_1977_);
v___x_2007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2007_, 0, _res.v0);
}
v___y_1980_ = v___x_2007_;
goto v___jp_1979_;
}
v___jp_1979_:
{
if (lean_ptr_tag(v___y_1980_) == 0)
{
lean_object* v_a_1981_; uint8_t v_tag_1982_; 
v_a_1981_ = lean_ctor_get(v___y_1980_, 0);
lean_inc(v_a_1981_);
lean_dec_ref_known(v___y_1980_, 1);
v_tag_1982_ = 0;
struct lean_results_1 _res = {v_a_1981_, v_tag_1982_};
return _res;
}
else
{
lean_object* v_a_1983_; uint8_t v_tag_1984_; 
v_a_1983_ = lean_ctor_get(v___y_1980_, 0);
lean_inc(v_a_1983_);
lean_dec_ref_known(v___y_1980_, 1);
v_tag_1984_ = 1;
struct lean_results_1 _res = {v_a_1983_, v_tag_1984_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_expandCoe___boxed(lean_object* v_e_2008_, lean_object* v_a_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_){
_start:
{
lean_object* v_res_2014_; 
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v_e_2008_, v_a_2009_, v_a_2010_, v_a_2011_, v_a_2012_);
v_res_2014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2014_, 0, _res.v0);
}
lean_dec(v_a_2012_);
lean_dec_ref(v_a_2011_);
lean_dec(v_a_2010_);
lean_dec_ref(v_a_2009_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__3(lean_object* v_00_u03b2_2015_){
_start:
{
lean_object* v___x_2016_; 
v___x_2016_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__5);
return v___x_2016_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2(lean_object* v_00_u03b2_2017_, lean_object* v_m_2018_, lean_object* v_a_2019_){
_start:
{
lean_object* v___x_2020_; 
v___x_2020_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___redArg(v_m_2018_, v_a_2019_);
return v___x_2020_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2021_, lean_object* v_m_2022_, lean_object* v_a_2023_){
_start:
{
lean_object* v_res_2024_; 
v_res_2024_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2(v_00_u03b2_2021_, v_m_2022_, v_a_2023_);
lean_dec(v_a_2023_);
lean_dec_ref(v_m_2022_);
return v_res_2024_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2025_, lean_object* v_x_2026_, lean_object* v_x_2027_){
_start:
{
uint8_t v___x_2028_; 
v___x_2028_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___redArg(v_x_2026_, v_x_2027_);
return v___x_2028_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2029_, lean_object* v_x_2030_, lean_object* v_x_2031_){
_start:
{
uint8_t v_res_2032_; lean_object* v_r_2033_; 
v_res_2032_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1(v_00_u03b2_2029_, v_x_2030_, v_x_2031_);
lean_dec_ref(v_x_2031_);
lean_dec_ref(v_x_2030_);
v_r_2033_ = lean_box(v_res_2032_);
return v_r_2033_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2_spec__5(lean_object* v_00_u03b2_2034_){
_start:
{
lean_object* v___x_2035_; 
v___x_2035_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2);
return v___x_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_2037_; 
v___x_2037_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2);
return v___x_2037_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v___dummy_2038_){
_start:
{
lean_object* v_res_2039_; 
v_res_2039_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2___redArg();
return v_res_2039_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2040_){
_start:
{
lean_object* v___x_2041_; 
v___x_2041_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0___closed__2);
return v___x_2041_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7(lean_object* v_00_u03b2_2042_, lean_object* v_a_2043_, lean_object* v_x_2044_){
_start:
{
lean_object* v___x_2045_; 
v___x_2045_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___redArg(v_a_2043_, v_x_2044_);
return v___x_2045_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7___boxed(lean_object* v_00_u03b2_2046_, lean_object* v_a_2047_, lean_object* v_x_2048_){
_start:
{
lean_object* v_res_2049_; 
v_res_2049_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__2_spec__7(v_00_u03b2_2046_, v_a_2047_, v_x_2048_);
lean_dec(v_x_2048_);
lean_dec(v_a_2047_);
return v_res_2049_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_2050_, lean_object* v_m_2051_, lean_object* v_a_2052_){
_start:
{
lean_object* v___x_2053_; 
v___x_2053_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___redArg(v_m_2051_, v_a_2052_);
return v___x_2053_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10___boxed(lean_object* v_00_u03b2_2054_, lean_object* v_m_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v_res_2057_; 
v_res_2057_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10(v_00_u03b2_2054_, v_m_2055_, v_a_2056_);
lean_dec_ref(v_a_2056_);
lean_dec_ref(v_m_2055_);
return v_res_2057_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13(lean_object* v_upperBound_2058_, lean_object* v___x_2059_, lean_object* v_pre_2060_, lean_object* v_post_2061_, uint8_t v_usedLetOnly_2062_, uint8_t v_skipConstInApp_2063_, uint8_t v_skipInstances_2064_, lean_object* v___x_2065_, lean_object* v_inst_2066_, lean_object* v_R_2067_, lean_object* v_a_2068_, lean_object* v_b_2069_, lean_object* v_c_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___redArg(v_upperBound_2058_, v___x_2059_, v_pre_2060_, v_post_2061_, v_usedLetOnly_2062_, v_skipConstInApp_2063_, v_skipInstances_2064_, v_a_2068_, v_b_2069_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13___boxed(lean_object** _args){
lean_object* v_upperBound_2080_ = _args[0];
lean_object* v___x_2081_ = _args[1];
lean_object* v_pre_2082_ = _args[2];
lean_object* v_post_2083_ = _args[3];
lean_object* v_usedLetOnly_2084_ = _args[4];
lean_object* v_skipConstInApp_2085_ = _args[5];
lean_object* v_skipInstances_2086_ = _args[6];
lean_object* v___x_2087_ = _args[7];
lean_object* v_inst_2088_ = _args[8];
lean_object* v_R_2089_ = _args[9];
lean_object* v_a_2090_ = _args[10];
lean_object* v_b_2091_ = _args[11];
lean_object* v_c_2092_ = _args[12];
lean_object* v___y_2093_ = _args[13];
lean_object* v___y_2094_ = _args[14];
lean_object* v___y_2095_ = _args[15];
lean_object* v___y_2096_ = _args[16];
lean_object* v___y_2097_ = _args[17];
lean_object* v___y_2098_ = _args[18];
lean_object* v___y_2099_ = _args[19];
_start:
{
uint8_t v_usedLetOnly_boxed_2100_; uint8_t v_skipConstInApp_boxed_2101_; uint8_t v_skipInstances_boxed_2102_; lean_object* v_res_2103_; 
v_usedLetOnly_boxed_2100_ = lean_unbox(v_usedLetOnly_2084_);
v_skipConstInApp_boxed_2101_ = lean_unbox(v_skipConstInApp_2085_);
v_skipInstances_boxed_2102_ = lean_unbox(v_skipInstances_2086_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__13(v_upperBound_2080_, v___x_2081_, v_pre_2082_, v_post_2083_, v_usedLetOnly_boxed_2100_, v_skipConstInApp_boxed_2101_, v_skipInstances_boxed_2102_, v___x_2087_, v_inst_2088_, v_R_2089_, v_a_2090_, v_b_2091_, v_c_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_);
v_res_2103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2103_, 0, _res.v0);
}
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2093_);
lean_dec(v___x_2087_);
lean_dec_ref(v___x_2081_);
lean_dec(v_upperBound_2080_);
return v_res_2103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19(lean_object* v_00_u03b1_2104_, lean_object* v_name_2105_, uint8_t v_bi_2106_, lean_object* v_type_2107_, lean_object* v_k_2108_, uint8_t v_kind_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___redArg(v_name_2105_, v_bi_2106_, v_type_2107_, v_k_2108_, v_kind_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19___boxed(lean_object* v_00_u03b1_2119_, lean_object* v_name_2120_, lean_object* v_bi_2121_, lean_object* v_type_2122_, lean_object* v_k_2123_, lean_object* v_kind_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_){
_start:
{
uint8_t v_bi_boxed_2132_; uint8_t v_kind_boxed_2133_; lean_object* v_res_2134_; 
v_bi_boxed_2132_ = lean_unbox(v_bi_2121_);
v_kind_boxed_2133_ = lean_unbox(v_kind_2124_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__14_spec__19(v_00_u03b1_2119_, v_name_2120_, v_bi_boxed_2132_, v_type_2122_, v_k_2123_, v_kind_boxed_2133_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
v_res_2134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2134_, 0, _res.v0);
}
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2125_);
return v_res_2134_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22(lean_object* v_00_u03b1_2135_, lean_object* v_name_2136_, lean_object* v_type_2137_, lean_object* v_val_2138_, lean_object* v_k_2139_, uint8_t v_nondep_2140_, uint8_t v_kind_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___redArg(v_name_2136_, v_type_2137_, v_val_2138_, v_k_2139_, v_nondep_2140_, v_kind_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22___boxed(lean_object* v_00_u03b1_2151_, lean_object* v_name_2152_, lean_object* v_type_2153_, lean_object* v_val_2154_, lean_object* v_k_2155_, lean_object* v_nondep_2156_, lean_object* v_kind_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_){
_start:
{
uint8_t v_nondep_boxed_2165_; uint8_t v_kind_boxed_2166_; lean_object* v_res_2167_; 
v_nondep_boxed_2165_ = lean_unbox(v_nondep_2156_);
v_kind_boxed_2166_ = lean_unbox(v_kind_2157_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__16_spec__22(v_00_u03b1_2151_, v_name_2152_, v_type_2153_, v_val_2154_, v_k_2155_, v_nondep_boxed_2165_, v_kind_boxed_2166_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_);
v_res_2167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2167_, 0, _res.v0);
}
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v___y_2158_);
return v_res_2167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24(lean_object* v_00_u03b1_2168_, lean_object* v_ref_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___redArg(v_ref_2169_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24___boxed(lean_object* v_00_u03b1_2177_, lean_object* v_ref_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_){
_start:
{
lean_object* v_res_2184_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17_spec__24(v_00_u03b1_2177_, v_ref_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
v_res_2184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2184_, 0, _res.v0);
}
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v___y_2180_);
lean_dec_ref(v___y_2179_);
return v_res_2184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17(lean_object* v_00_u03b1_2185_, lean_object* v_x_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___redArg(v_x_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17___boxed(lean_object* v_00_u03b1_2196_, lean_object* v_x_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v_res_2205_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__17(v_00_u03b1_2196_, v_x_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
v_res_2205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2205_, 0, _res.v0);
}
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2198_);
return v_res_2205_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18(lean_object* v_00_u03b2_2206_, lean_object* v_m_2207_, lean_object* v_a_2208_, lean_object* v_b_2209_){
_start:
{
lean_object* v___x_2210_; 
v___x_2210_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18___redArg(v_m_2207_, v_a_2208_, v_b_2209_);
return v___x_2210_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_2211_, lean_object* v_x_2212_, size_t v_x_2213_, lean_object* v_x_2214_){
_start:
{
uint8_t v___x_2215_; 
v___x_2215_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___redArg(v_x_2212_, v_x_2213_, v_x_2214_);
return v___x_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2216_, lean_object* v_x_2217_, lean_object* v_x_2218_, lean_object* v_x_2219_){
_start:
{
size_t v_x_30066__boxed_2220_; uint8_t v_res_2221_; lean_object* v_r_2222_; 
v_x_30066__boxed_2220_ = lean_unbox_usize(v_x_2218_);
lean_dec(v_x_2218_);
v_res_2221_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_2216_, v_x_2217_, v_x_30066__boxed_2220_, v_x_2219_);
lean_dec_ref(v_x_2219_);
lean_dec_ref(v_x_2217_);
v_r_2222_ = lean_box(v_res_2221_);
return v_r_2222_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14(lean_object* v_00_u03b2_2223_, lean_object* v_a_2224_, lean_object* v_x_2225_){
_start:
{
lean_object* v___x_2226_; 
v___x_2226_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___redArg(v_a_2224_, v_x_2225_);
return v___x_2226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14___boxed(lean_object* v_00_u03b2_2227_, lean_object* v_a_2228_, lean_object* v_x_2229_){
_start:
{
lean_object* v_res_2230_; 
v_res_2230_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__10_spec__14(v_00_u03b2_2227_, v_a_2228_, v_x_2229_);
lean_dec(v_x_2229_);
lean_dec_ref(v_a_2228_);
return v_res_2230_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26(lean_object* v_00_u03b2_2231_, lean_object* v_a_2232_, lean_object* v_x_2233_){
_start:
{
uint8_t v___x_2234_; 
v___x_2234_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___redArg(v_a_2232_, v_x_2233_);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26___boxed(lean_object* v_00_u03b2_2235_, lean_object* v_a_2236_, lean_object* v_x_2237_){
_start:
{
uint8_t v_res_2238_; lean_object* v_r_2239_; 
v_res_2238_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__26(v_00_u03b2_2235_, v_a_2236_, v_x_2237_);
lean_dec(v_x_2237_);
lean_dec_ref(v_a_2236_);
v_r_2239_ = lean_box(v_res_2238_);
return v_r_2239_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27(lean_object* v_00_u03b2_2240_, lean_object* v_data_2241_){
_start:
{
lean_object* v___x_2242_; 
v___x_2242_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27___redArg(v_data_2241_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28(lean_object* v_00_u03b2_2243_, lean_object* v_a_2244_, lean_object* v_b_2245_, lean_object* v_x_2246_){
_start:
{
lean_object* v___x_2247_; 
v___x_2247_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__28___redArg(v_a_2244_, v_b_2245_, v_x_2246_);
return v___x_2247_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8(lean_object* v_00_u03b2_2248_, lean_object* v_keys_2249_, lean_object* v_vals_2250_, lean_object* v_heq_2251_, lean_object* v_k_2252_, uint8_t v_miss_2253_, size_t v_i_2254_){
_start:
{
uint8_t v___x_2255_; 
v___x_2255_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___redArg(v_keys_2249_, v_k_2252_, v_miss_2253_, v_i_2254_);
return v___x_2255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8___boxed(lean_object* v_00_u03b2_2256_, lean_object* v_keys_2257_, lean_object* v_vals_2258_, lean_object* v_heq_2259_, lean_object* v_k_2260_, lean_object* v_miss_2261_, lean_object* v_i_2262_){
_start:
{
uint8_t v_miss_boxed_2263_; size_t v_i_boxed_2264_; uint8_t v_res_2265_; lean_object* v_r_2266_; 
v_miss_boxed_2263_ = lean_unbox(v_miss_2261_);
v_i_boxed_2264_ = lean_unbox_usize(v_i_2262_);
lean_dec(v_i_2262_);
v_res_2265_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__1_spec__3_spec__8(v_00_u03b2_2256_, v_keys_2257_, v_vals_2258_, v_heq_2259_, v_k_2260_, v_miss_boxed_2263_, v_i_boxed_2264_);
lean_dec_ref(v_k_2260_);
lean_dec_ref(v_vals_2258_);
lean_dec_ref(v_keys_2257_);
v_r_2266_ = lean_box(v_res_2265_);
return v_r_2266_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29(lean_object* v_00_u03b2_2267_, lean_object* v_i_2268_, lean_object* v_source_2269_, lean_object* v_target_2270_){
_start:
{
lean_object* v___x_2271_; 
v___x_2271_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29___redArg(v_i_2268_, v_source_2269_, v_target_2270_);
return v___x_2271_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30(lean_object* v_00_u03b2_2272_, lean_object* v_x_2273_, lean_object* v_x_2274_){
_start:
{
lean_object* v___x_2275_; 
v___x_2275_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_expandCoe_spec__1_spec__4_spec__18_spec__27_spec__29_spec__30___redArg(v_x_2273_, v_x_2274_);
return v___x_2275_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0(lean_object* v_name_2276_, lean_object* v_decl_2277_, lean_object* v_ref_2278_){
_start:
{
lean_object* v_defValue_2280_; lean_object* v_descr_2281_; lean_object* v_deprecation_x3f_2282_; lean_object* v___x_2283_; uint8_t v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
v_defValue_2280_ = lean_ctor_get(v_decl_2277_, 0);
v_descr_2281_ = lean_ctor_get(v_decl_2277_, 1);
v_deprecation_x3f_2282_ = lean_ctor_get(v_decl_2277_, 2);
v___x_2283_ = lean_alloc_ctor(1, 0, 1);
v___x_2284_ = lean_unbox(v_defValue_2280_);
lean_ctor_set_uint8(v___x_2283_, 0, v___x_2284_);
lean_inc(v_deprecation_x3f_2282_);
lean_inc_ref(v_descr_2281_);
lean_inc_n(v_name_2276_, 2);
v___x_2285_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2285_, 0, v_name_2276_);
lean_ctor_set(v___x_2285_, 1, v_ref_2278_);
lean_ctor_set(v___x_2285_, 2, v___x_2283_);
lean_ctor_set(v___x_2285_, 3, v_descr_2281_);
lean_ctor_set(v___x_2285_, 4, v_deprecation_x3f_2282_);
v___x_2286_ = lean_register_option(v_name_2276_, v___x_2285_);
if (lean_ptr_tag(v___x_2286_) == 0)
{
lean_object* v___x_2287_; uint8_t v_tag_2288_; 
lean_dec_ref_known(v___x_2286_, 1);
lean_inc(v_defValue_2280_);
v___x_2287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2287_, 0, v_name_2276_);
lean_ctor_set(v___x_2287_, 1, v_defValue_2280_);
v_tag_2288_ = 0;
struct lean_results_1 _res = {v___x_2287_, v_tag_2288_};
return _res;
}
else
{
lean_object* v_a_2289_; uint8_t v_tag_2290_; 
lean_dec(v_name_2276_);
v_a_2289_ = lean_ctor_get(v___x_2286_, 0);
lean_inc(v_a_2289_);
lean_dec_ref_known(v___x_2286_, 1);
v_tag_2290_ = 1;
struct lean_results_1 _res = {v_a_2289_, v_tag_2290_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_2291_, lean_object* v_decl_2292_, lean_object* v_ref_2293_, lean_object* v_a_2294_){
_start:
{
lean_object* v_res_2295_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0(v_name_2291_, v_decl_2292_, v_ref_2293_);
v_res_2295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2295_, 0, _res.v0);
}
lean_dec_ref(v_decl_2292_);
return v_res_2295_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2310_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_));
v___x_2311_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_));
v___x_2312_ = ((lean_object*)(l___private_Lean_Meta_Coe_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4__spec__0(v___x_2310_, v___x_2311_, v___x_2312_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4____boxed(lean_object* v_a_2315_){
_start:
{
lean_object* v_res_2316_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4_();
v_res_2316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2316_, 0, _res.v0);
}
return v_res_2316_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(lean_object* v_msg_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_){
_start:
{
lean_object* v_ref_2323_; lean_object* v___y_2324_; uint8_t v___y_2325_; lean_object* v___x_2326_; uint8_t v_tag_2327_; 
v_ref_2323_ = lean_ctor_get(v___y_2320_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_expandCoe_spec__0_spec__0_spec__4_spec__8(v_msg_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_);
v___y_2324_ = _res.v0;
v___y_2325_ = _res.v1;
}
lean_inc(v_ref_2323_);
v___x_2326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2326_, 0, v_ref_2323_);
lean_ctor_set(v___x_2326_, 1, v___y_2324_);
v_tag_2327_ = 1;
struct lean_results_1 _res = {v___x_2326_, v_tag_2327_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg___boxed(lean_object* v_msg_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
lean_object* v_res_2334_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(v_msg_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_);
v_res_2334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2334_, 0, _res.v0);
}
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
lean_dec(v___y_2330_);
lean_dec_ref(v___y_2329_);
return v_res_2334_;
}
}
static lean_object* _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4(void){
_start:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__3));
v___x_2343_ = l_Lean_stringToMessageData(v___x_2342_);
return v___x_2343_;
}
}
static lean_object* _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6(void){
_start:
{
lean_object* v___x_2345_; lean_object* v___x_2346_; 
v___x_2345_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__5));
v___x_2346_ = l_Lean_stringToMessageData(v___x_2345_);
return v___x_2346_;
}
}
static lean_object* _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8(void){
_start:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2348_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__7));
v___x_2349_ = l_Lean_stringToMessageData(v___x_2348_);
return v___x_2349_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceSimpleRecordingNames_x3f(lean_object* v_expr_2350_, lean_object* v_expectedType_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_){
_start:
{
lean_object* v___x_2357_; 
lean_inc_ref(v_expr_2350_);
v___x_2357_ = lean_infer_type(v_expr_2350_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
if (lean_ptr_tag(v___x_2357_) == 0)
{
lean_object* v_a_2358_; lean_object* v___y_2359_; uint8_t v___y_2360_; 
v_a_2358_ = lean_ctor_get(v___x_2357_, 0);
lean_inc_n(v_a_2358_, 2);
lean_dec_ref_known(v___x_2357_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_2358_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
lean_object* v___y_2361_; uint8_t v___y_2362_; 
lean_inc_ref(v_expectedType_2351_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_expectedType_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2361_ = _res.v0;
v___y_2362_ = _res.v1;
}
if (v___y_2362_ == 0)
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; 
v___x_2363_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__1));
v___x_2364_ = lean_box(0);
v___x_2365_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___y_2361_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
v___x_2366_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2366_, 0, v___y_2359_);
lean_ctor_set(v___x_2366_, 1, v___x_2365_);
lean_inc_ref(v___x_2366_);
v___x_2367_ = l_Lean_mkConst(v___x_2363_, v___x_2366_);
v___x_2368_ = lean_unsigned_to_nat(3u);
v___x_2369_ = lean_mk_empty_array_with_capacity(v___x_2368_);
lean_inc(v_a_2358_);
v___x_2370_ = lean_array_push(v___x_2369_, v_a_2358_);
lean_inc_ref(v_expr_2350_);
v___x_2371_ = lean_array_push(v___x_2370_, v_expr_2350_);
lean_inc_ref(v_expectedType_2351_);
v___x_2372_ = lean_array_push(v___x_2371_, v_expectedType_2351_);
v___x_2373_ = l_Lean_mkAppN(v___x_2367_, v___x_2372_);
lean_dec_ref(v___x_2372_);
v___x_2374_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2373_, v___x_2374_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
if (v___y_2376_ == 0)
{
if (!lean_is_scalar(v___y_2375_))
{
lean_object* v_a_2379_; lean_object* v___x_2381_; uint8_t v_isShared_2382_; uint8_t v_isSharedCheck_2431_; 
v_a_2379_ = lean_ctor_get(v___y_2375_, 0);
v_isSharedCheck_2431_ = !lean_is_exclusive(v___y_2375_);
if (v_isSharedCheck_2431_ == 0)
{
v___x_2381_ = v___y_2375_;
v_isShared_2382_ = v_isSharedCheck_2431_;
goto v_resetjp_2380_;
}
else
{
lean_inc(v_a_2379_);
lean_dec(v___y_2375_);
v___x_2381_ = lean_box(0);
v_isShared_2382_ = v_isSharedCheck_2431_;
goto v_resetjp_2380_;
}
v_resetjp_2380_:
{
lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; lean_object* v___x_2390_; lean_object* v___x_2391_; lean_object* v___y_2392_; uint8_t v___y_2393_; 
v___x_2383_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__2));
v___x_2384_ = l_Lean_mkConst(v___x_2383_, v___x_2366_);
v___x_2385_ = lean_unsigned_to_nat(4u);
v___x_2386_ = lean_mk_empty_array_with_capacity(v___x_2385_);
v___x_2387_ = lean_array_push(v___x_2386_, v_a_2358_);
lean_inc_ref(v_expr_2350_);
v___x_2388_ = lean_array_push(v___x_2387_, v_expr_2350_);
lean_inc_ref(v_expectedType_2351_);
v___x_2389_ = lean_array_push(v___x_2388_, v_expectedType_2351_);
v___x_2390_ = lean_array_push(v___x_2389_, v_a_2379_);
v___x_2391_ = l_Lean_mkAppN(v___x_2384_, v___x_2390_);
lean_dec_ref(v___x_2390_);
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v___x_2391_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
if (v___y_2393_ == 0)
{
lean_object* v_fst_2399_; lean_object* v___x_2400_; 
v_fst_2399_ = lean_ctor_get(v___y_2392_, 0);
lean_inc(v_fst_2399_);
v___x_2400_ = lean_infer_type(v_fst_2399_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
if (lean_ptr_tag(v___x_2400_) == 0)
{
lean_object* v_a_2401_; lean_object* v___y_2402_; uint8_t v___y_2403_; 
v_a_2401_ = lean_ctor_get(v___x_2400_, 0);
lean_inc(v_a_2401_);
lean_dec_ref_known(v___x_2400_, 1);
lean_inc_ref(v_expectedType_2351_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2401_, v_expectedType_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2402_ = _res.v0;
v___y_2403_ = _res.v1;
}
if (v___y_2403_ == 0)
{
uint8_t v___x_2404_; 
v___x_2404_ = lean_unbox(v___y_2402_);
lean_dec(v___y_2402_);
if (v___x_2404_ == 0)
{
lean_object* v___x_2406_; uint8_t v_isShared_2407_; uint8_t v_isSharedCheck_2424_; 
lean_inc(v_fst_2399_);
lean_del_object(v___x_2381_);
v_isSharedCheck_2424_ = !lean_is_exclusive(v___y_2392_);
if (v_isSharedCheck_2424_ == 0)
{
lean_object* v_unused_2425_; lean_object* v_unused_2426_; 
v_unused_2425_ = lean_ctor_get(v___y_2392_, 1);
lean_dec(v_unused_2425_);
v_unused_2426_ = lean_ctor_get(v___y_2392_, 0);
lean_dec(v_unused_2426_);
v___x_2406_ = v___y_2392_;
v_isShared_2407_ = v_isSharedCheck_2424_;
goto v_resetjp_2405_;
}
else
{
lean_dec(v___y_2392_);
v___x_2406_ = lean_box(0);
v_isShared_2407_ = v_isSharedCheck_2424_;
goto v_resetjp_2405_;
}
v_resetjp_2405_:
{
lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2411_; 
v___x_2408_ = lean_obj_once(&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4, &l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4_once, _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__4);
v___x_2409_ = l_Lean_indentExpr(v_expr_2350_);
if (v_isShared_2407_ == 0)
{
lean_ctor_set_tag(v___x_2406_, 8);
lean_ctor_set(v___x_2406_, 1, v___x_2409_);
lean_ctor_set(v___x_2406_, 0, v___x_2408_);
v___x_2411_ = v___x_2406_;
goto v_reusejp_2410_;
}
else
{
lean_object* v_reuseFailAlloc_2423_; 
v_reuseFailAlloc_2423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2423_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2423_, 1, v___x_2409_);
v___x_2411_ = v_reuseFailAlloc_2423_;
goto v_reusejp_2410_;
}
v_reusejp_2410_:
{
lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; lean_object* v___y_2420_; uint8_t v___y_2421_; uint8_t v_tag_2422_; 
v___x_2412_ = lean_obj_once(&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6, &l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6_once, _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__6);
v___x_2413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2411_);
lean_ctor_set(v___x_2413_, 1, v___x_2412_);
v___x_2414_ = l_Lean_indentExpr(v_expectedType_2351_);
v___x_2415_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2415_, 0, v___x_2413_);
lean_ctor_set(v___x_2415_, 1, v___x_2414_);
v___x_2416_ = lean_obj_once(&l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8, &l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8_once, _init_l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__8);
v___x_2417_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2417_, 0, v___x_2415_);
lean_ctor_set(v___x_2417_, 1, v___x_2416_);
v___x_2418_ = l_Lean_indentExpr(v_fst_2399_);
v___x_2419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2419_, 0, v___x_2417_);
lean_ctor_set(v___x_2419_, 1, v___x_2418_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(v___x_2419_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_);
v___y_2420_ = _res.v0;
v___y_2421_ = _res.v1;
}
v_tag_2422_ = 1;
struct lean_results_1 _res = {v___y_2420_, v_tag_2422_};
return _res;
}
}
}
else
{
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
goto v___jp_2394_;
}
}
else
{
uint8_t v_tag_2427_; 
lean_dec(v___y_2392_);
lean_del_object(v___x_2381_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_tag_2427_ = 1;
struct lean_results_1 _res = {v___y_2402_, v_tag_2427_};
return _res;
}
}
else
{
lean_object* v_a_2428_; uint8_t v_tag_2429_; 
lean_dec(v___y_2392_);
lean_del_object(v___x_2381_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_a_2428_ = lean_ctor_get(v___x_2400_, 0);
lean_inc(v_a_2428_);
lean_dec_ref_known(v___x_2400_, 1);
v_tag_2429_ = 1;
struct lean_results_1 _res = {v_a_2428_, v_tag_2429_};
return _res;
}
v___jp_2394_:
{
lean_object* v___x_2396_; 
if (v_isShared_2382_ == 0)
{
lean_ctor_set(v___x_2381_, 0, v___y_2392_);
v___x_2396_ = v___x_2381_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v___y_2392_);
v___x_2396_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
uint8_t v_tag_2397_; 
v_tag_2397_ = 0;
struct lean_results_1 _res = {v___x_2396_, v_tag_2397_};
return _res;
}
}
}
else
{
uint8_t v_tag_2430_; 
lean_del_object(v___x_2381_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_tag_2430_ = 1;
struct lean_results_1 _res = {v___y_2392_, v_tag_2430_};
return _res;
}
}
}
else
switch(lean_unbox(v___y_2375_))
{
case 0:
{
lean_object* v___x_2377_; uint8_t v_tag_2378_; 
lean_dec_ref_known(v___x_2366_, 2);
lean_dec(v_a_2358_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v___x_2377_ = lean_box(0);
v_tag_2378_ = 0;
struct lean_results_1 _res = {v___x_2377_, v_tag_2378_};
return _res;
}
case 2:
{
lean_object* v___x_2432_; uint8_t v_tag_2433_; 
lean_dec_ref_known(v___x_2366_, 2);
lean_dec(v_a_2358_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v___x_2432_ = lean_box(2);
v_tag_2433_ = 0;
struct lean_results_1 _res = {v___x_2432_, v_tag_2433_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2434_; 
lean_dec_ref_known(v___x_2366_, 2);
lean_dec(v_a_2358_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_tag_2434_ = 1;
struct lean_results_1 _res = {v___y_2375_, v_tag_2434_};
return _res;
}
}
else
{
uint8_t v_tag_2435_; 
lean_dec(v___y_2359_);
lean_dec(v_a_2358_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_tag_2435_ = 1;
struct lean_results_1 _res = {v___y_2361_, v_tag_2435_};
return _res;
}
}
else
{
uint8_t v_tag_2436_; 
lean_dec(v_a_2358_);
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_tag_2436_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2436_};
return _res;
}
}
else
{
lean_object* v_a_2437_; uint8_t v_tag_2438_; 
lean_dec_ref(v_expectedType_2351_);
lean_dec_ref(v_expr_2350_);
v_a_2437_ = lean_ctor_get(v___x_2357_, 0);
lean_inc(v_a_2437_);
lean_dec_ref_known(v___x_2357_, 1);
v_tag_2438_ = 1;
struct lean_results_1 _res = {v_a_2437_, v_tag_2438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceSimpleRecordingNames_x3f___boxed(lean_object* v_expr_2439_, lean_object* v_expectedType_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_){
_start:
{
lean_object* v_res_2446_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceSimpleRecordingNames_x3f(v_expr_2439_, v_expectedType_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_);
v_res_2446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2446_, 0, _res.v0);
}
lean_dec(v_a_2444_);
lean_dec_ref(v_a_2443_);
lean_dec(v_a_2442_);
lean_dec_ref(v_a_2441_);
return v_res_2446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0(lean_object* v_00_u03b1_2447_, lean_object* v_msg_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(v_msg_2448_, v___y_2449_, v___y_2450_, v___y_2451_, v___y_2452_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___boxed(lean_object* v_00_u03b1_2456_, lean_object* v_msg_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_){
_start:
{
lean_object* v_res_2463_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0(v_00_u03b1_2456_, v_msg_2457_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_);
v_res_2463_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2463_, 0, _res.v0);
}
lean_dec(v___y_2461_);
lean_dec_ref(v___y_2460_);
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
return v_res_2463_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceSimple_x3f(lean_object* v_expr_2464_, lean_object* v_expectedType_2465_, lean_object* v_a_2466_, lean_object* v_a_2467_, lean_object* v_a_2468_, lean_object* v_a_2469_){
_start:
{
lean_object* v___y_2471_; uint8_t v___y_2472_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceSimpleRecordingNames_x3f(v_expr_2464_, v_expectedType_2465_, v_a_2466_, v_a_2467_, v_a_2468_, v_a_2469_);
v___y_2471_ = _res.v0;
v___y_2472_ = _res.v1;
}
if (v___y_2472_ == 0)
{
if (!lean_is_scalar(v___y_2471_))
{
lean_object* v_a_2475_; lean_object* v___x_2477_; uint8_t v_isShared_2478_; uint8_t v_isSharedCheck_2484_; 
v_a_2475_ = lean_ctor_get(v___y_2471_, 0);
v_isSharedCheck_2484_ = !lean_is_exclusive(v___y_2471_);
if (v_isSharedCheck_2484_ == 0)
{
v___x_2477_ = v___y_2471_;
v_isShared_2478_ = v_isSharedCheck_2484_;
goto v_resetjp_2476_;
}
else
{
lean_inc(v_a_2475_);
lean_dec(v___y_2471_);
v___x_2477_ = lean_box(0);
v_isShared_2478_ = v_isSharedCheck_2484_;
goto v_resetjp_2476_;
}
v_resetjp_2476_:
{
lean_object* v_fst_2479_; lean_object* v___x_2481_; 
v_fst_2479_ = lean_ctor_get(v_a_2475_, 0);
lean_inc(v_fst_2479_);
lean_dec(v_a_2475_);
if (v_isShared_2478_ == 0)
{
lean_ctor_set(v___x_2477_, 0, v_fst_2479_);
v___x_2481_ = v___x_2477_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2483_; 
v_reuseFailAlloc_2483_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2483_, 0, v_fst_2479_);
v___x_2481_ = v_reuseFailAlloc_2483_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
uint8_t v_tag_2482_; 
v_tag_2482_ = 0;
struct lean_results_1 _res = {v___x_2481_, v_tag_2482_};
return _res;
}
}
}
else
switch(lean_unbox(v___y_2471_))
{
case 0:
{
lean_object* v___x_2473_; uint8_t v_tag_2474_; 
v___x_2473_ = lean_box(0);
v_tag_2474_ = 0;
struct lean_results_1 _res = {v___x_2473_, v_tag_2474_};
return _res;
}
case 2:
{
lean_object* v___x_2485_; uint8_t v_tag_2486_; 
v___x_2485_ = lean_box(2);
v_tag_2486_ = 0;
struct lean_results_1 _res = {v___x_2485_, v_tag_2486_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2487_; 
v_tag_2487_ = 1;
struct lean_results_1 _res = {v___y_2471_, v_tag_2487_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceSimple_x3f___boxed(lean_object* v_expr_2488_, lean_object* v_expectedType_2489_, lean_object* v_a_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_){
_start:
{
lean_object* v_res_2495_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceSimple_x3f(v_expr_2488_, v_expectedType_2489_, v_a_2490_, v_a_2491_, v_a_2492_, v_a_2493_);
v_res_2495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2495_, 0, _res.v0);
}
lean_dec(v_a_2493_);
lean_dec_ref(v_a_2492_);
lean_dec(v_a_2491_);
lean_dec_ref(v_a_2490_);
return v_res_2495_;
}
}
static lean_object* _init_l_Lean_Meta_coerceToFunction_x3f___closed__4(void){
_start:
{
lean_object* v___x_2503_; lean_object* v___x_2504_; 
v___x_2503_ = ((lean_object*)(l_Lean_Meta_coerceToFunction_x3f___closed__3));
v___x_2504_ = l_Lean_stringToMessageData(v___x_2503_);
return v___x_2504_;
}
}
static lean_object* _init_l_Lean_Meta_coerceToFunction_x3f___closed__6(void){
_start:
{
lean_object* v___x_2506_; lean_object* v___x_2507_; 
v___x_2506_ = ((lean_object*)(l_Lean_Meta_coerceToFunction_x3f___closed__5));
v___x_2507_ = l_Lean_stringToMessageData(v___x_2506_);
return v___x_2507_;
}
}
static lean_object* _init_l_Lean_Meta_coerceToFunction_x3f___closed__8(void){
_start:
{
lean_object* v___x_2509_; lean_object* v___x_2510_; 
v___x_2509_ = ((lean_object*)(l_Lean_Meta_coerceToFunction_x3f___closed__7));
v___x_2510_ = l_Lean_stringToMessageData(v___x_2509_);
return v___x_2510_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceToFunction_x3f(lean_object* v_expr_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v___x_2517_; 
lean_inc_ref(v_expr_2511_);
v___x_2517_ = lean_infer_type(v_expr_2511_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
if (lean_ptr_tag(v___x_2517_) == 0)
{
lean_object* v_a_2518_; lean_object* v___x_2520_; uint8_t v_isShared_2521_; uint8_t v_isSharedCheck_2599_; 
v_a_2518_ = lean_ctor_get(v___x_2517_, 0);
v_isSharedCheck_2599_ = !lean_is_exclusive(v___x_2517_);
if (v_isSharedCheck_2599_ == 0)
{
v___x_2520_ = v___x_2517_;
v_isShared_2521_ = v_isSharedCheck_2599_;
goto v_resetjp_2519_;
}
else
{
lean_inc(v_a_2518_);
lean_dec(v___x_2517_);
v___x_2520_ = lean_box(0);
v_isShared_2521_ = v_isSharedCheck_2599_;
goto v_resetjp_2519_;
}
v_resetjp_2519_:
{
lean_object* v___y_2522_; uint8_t v___y_2523_; 
lean_inc(v_a_2518_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_2518_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2522_ = _res.v0;
v___y_2523_ = _res.v1;
}
if (v___y_2523_ == 0)
{
lean_object* v___y_2524_; uint8_t v___y_2525_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2524_ = _res.v0;
v___y_2525_ = _res.v1;
}
if (v___y_2525_ == 0)
{
lean_object* v___x_2526_; lean_object* v___y_2527_; uint8_t v___y_2528_; 
lean_inc(v___y_2524_);
v___x_2526_ = l_Lean_mkSort(v___y_2524_);
lean_inc(v_a_2518_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_a_2518_, v___x_2526_, v_a_2514_, v_a_2515_);
v___y_2527_ = _res.v0;
v___y_2528_ = _res.v1;
}
if (v___y_2528_ == 0)
{
lean_object* v___x_2530_; 
if (v_isShared_2521_ == 0)
{
lean_ctor_set_tag(v___x_2520_, 1);
lean_ctor_set(v___x_2520_, 0, v___y_2527_);
v___x_2530_ = v___x_2520_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v___y_2527_);
v___x_2530_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
uint8_t v___x_2531_; lean_object* v___x_2532_; lean_object* v___y_2533_; uint8_t v___y_2534_; 
v___x_2531_ = 0;
v___x_2532_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2530_, v___x_2531_, v___x_2532_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
if (v___y_2534_ == 0)
{
lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___y_2542_; uint8_t v___y_2543_; 
v___x_2535_ = ((lean_object*)(l_Lean_Meta_coerceToFunction_x3f___closed__1));
v___x_2536_ = lean_box(0);
v___x_2537_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2537_, 0, v___y_2524_);
lean_ctor_set(v___x_2537_, 1, v___x_2536_);
v___x_2538_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2538_, 0, v___y_2522_);
lean_ctor_set(v___x_2538_, 1, v___x_2537_);
lean_inc_ref(v___x_2538_);
v___x_2539_ = l_Lean_Expr_const___override(v___x_2535_, v___x_2538_);
lean_inc(v___y_2533_);
lean_inc(v_a_2518_);
v___x_2540_ = l_Lean_mkAppB(v___x_2539_, v_a_2518_, v___y_2533_);
v___x_2541_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2540_, v___x_2541_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
if (lean_obj_tag(v___y_2542_) == 1)
{
lean_object* v_a_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2591_; 
v_a_2544_ = lean_ctor_get(v___y_2542_, 0);
v_isSharedCheck_2591_ = !lean_is_exclusive(v___y_2542_);
if (v_isSharedCheck_2591_ == 0)
{
v___x_2546_ = v___y_2542_;
v_isShared_2547_ = v_isSharedCheck_2591_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_a_2544_);
lean_dec(v___y_2542_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2591_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; lean_object* v___y_2551_; uint8_t v___y_2552_; 
v___x_2548_ = ((lean_object*)(l_Lean_Meta_coerceToFunction_x3f___closed__2));
v___x_2549_ = l_Lean_Expr_const___override(v___x_2548_, v___x_2538_);
lean_inc_ref(v_expr_2511_);
lean_inc(v_a_2544_);
v___x_2550_ = l_Lean_mkApp4(v___x_2549_, v_a_2518_, v___y_2533_, v_a_2544_, v_expr_2511_);
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v___x_2550_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2551_ = _res.v0;
v___y_2552_ = _res.v1;
}
if (v___y_2552_ == 0)
{
lean_object* v_fst_2553_; lean_object* v___x_2555_; uint8_t v_isShared_2556_; uint8_t v_isSharedCheck_2588_; 
v_fst_2553_ = lean_ctor_get(v___y_2551_, 0);
v_isSharedCheck_2588_ = !lean_is_exclusive(v___y_2551_);
if (v_isSharedCheck_2588_ == 0)
{
lean_object* v_unused_2589_; 
v_unused_2589_ = lean_ctor_get(v___y_2551_, 1);
lean_dec(v_unused_2589_);
v___x_2555_ = v___y_2551_;
v_isShared_2556_ = v_isSharedCheck_2588_;
goto v_resetjp_2554_;
}
else
{
lean_inc(v_fst_2553_);
lean_dec(v___y_2551_);
v___x_2555_ = lean_box(0);
v_isShared_2556_ = v_isSharedCheck_2588_;
goto v_resetjp_2554_;
}
v_resetjp_2554_:
{
lean_object* v___x_2562_; 
lean_inc(v_fst_2553_);
v___x_2562_ = lean_infer_type(v_fst_2553_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
if (lean_ptr_tag(v___x_2562_) == 0)
{
lean_object* v_a_2563_; lean_object* v___x_2564_; 
v_a_2563_ = lean_ctor_get(v___x_2562_, 0);
lean_inc(v_a_2563_);
lean_dec_ref_known(v___x_2562_, 1);
v___x_2564_ = lean_whnf(v_a_2563_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
if (lean_ptr_tag(v___x_2564_) == 0)
{
lean_object* v_a_2565_; uint8_t v___x_2566_; 
v_a_2565_ = lean_ctor_get(v___x_2564_, 0);
lean_inc(v_a_2565_);
lean_dec_ref_known(v___x_2564_, 1);
v___x_2566_ = l_Lean_Expr_isForall(v_a_2565_);
lean_dec(v_a_2565_);
if (v___x_2566_ == 0)
{
lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2570_; 
lean_del_object(v___x_2546_);
v___x_2567_ = lean_obj_once(&l_Lean_Meta_coerceToFunction_x3f___closed__4, &l_Lean_Meta_coerceToFunction_x3f___closed__4_once, _init_l_Lean_Meta_coerceToFunction_x3f___closed__4);
v___x_2568_ = l_Lean_indentExpr(v_expr_2511_);
if (v_isShared_2556_ == 0)
{
lean_ctor_set_tag(v___x_2555_, 8);
lean_ctor_set(v___x_2555_, 1, v___x_2568_);
lean_ctor_set(v___x_2555_, 0, v___x_2567_);
v___x_2570_ = v___x_2555_;
goto v_reusejp_2569_;
}
else
{
lean_object* v_reuseFailAlloc_2583_; 
v_reuseFailAlloc_2583_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2583_, 0, v___x_2567_);
lean_ctor_set(v_reuseFailAlloc_2583_, 1, v___x_2568_);
v___x_2570_ = v_reuseFailAlloc_2583_;
goto v_reusejp_2569_;
}
v_reusejp_2569_:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; lean_object* v___y_2580_; uint8_t v___y_2581_; uint8_t v_tag_2582_; 
v___x_2571_ = lean_obj_once(&l_Lean_Meta_coerceToFunction_x3f___closed__6, &l_Lean_Meta_coerceToFunction_x3f___closed__6_once, _init_l_Lean_Meta_coerceToFunction_x3f___closed__6);
v___x_2572_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2572_, 0, v___x_2570_);
lean_ctor_set(v___x_2572_, 1, v___x_2571_);
v___x_2573_ = l_Lean_indentExpr(v_fst_2553_);
v___x_2574_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2574_, 0, v___x_2572_);
lean_ctor_set(v___x_2574_, 1, v___x_2573_);
v___x_2575_ = lean_obj_once(&l_Lean_Meta_coerceToFunction_x3f___closed__8, &l_Lean_Meta_coerceToFunction_x3f___closed__8_once, _init_l_Lean_Meta_coerceToFunction_x3f___closed__8);
v___x_2576_ = l_Lean_indentExpr(v_a_2544_);
v___x_2577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2577_, 0, v___x_2575_);
lean_ctor_set(v___x_2577_, 1, v___x_2576_);
v___x_2578_ = l_Lean_MessageData_hint_x27(v___x_2577_);
v___x_2579_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2579_, 0, v___x_2574_);
lean_ctor_set(v___x_2579_, 1, v___x_2578_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(v___x_2579_, v_a_2512_, v_a_2513_, v_a_2514_, v_a_2515_);
v___y_2580_ = _res.v0;
v___y_2581_ = _res.v1;
}
v_tag_2582_ = 1;
struct lean_results_1 _res = {v___y_2580_, v_tag_2582_};
return _res;
}
}
else
{
lean_del_object(v___x_2555_);
lean_dec(v_a_2544_);
lean_dec_ref(v_expr_2511_);
goto v___jp_2557_;
}
}
else
{
lean_object* v_a_2584_; uint8_t v_tag_2585_; 
lean_del_object(v___x_2555_);
lean_dec(v_fst_2553_);
lean_del_object(v___x_2546_);
lean_dec(v_a_2544_);
lean_dec_ref(v_expr_2511_);
v_a_2584_ = lean_ctor_get(v___x_2564_, 0);
lean_inc(v_a_2584_);
lean_dec_ref_known(v___x_2564_, 1);
v_tag_2585_ = 1;
struct lean_results_1 _res = {v_a_2584_, v_tag_2585_};
return _res;
}
}
else
{
lean_object* v_a_2586_; uint8_t v_tag_2587_; 
lean_del_object(v___x_2555_);
lean_dec(v_fst_2553_);
lean_del_object(v___x_2546_);
lean_dec(v_a_2544_);
lean_dec_ref(v_expr_2511_);
v_a_2586_ = lean_ctor_get(v___x_2562_, 0);
lean_inc(v_a_2586_);
lean_dec_ref_known(v___x_2562_, 1);
v_tag_2587_ = 1;
struct lean_results_1 _res = {v_a_2586_, v_tag_2587_};
return _res;
}
v___jp_2557_:
{
lean_object* v___x_2559_; 
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 0, v_fst_2553_);
v___x_2559_ = v___x_2546_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_fst_2553_);
v___x_2559_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
uint8_t v_tag_2560_; 
v_tag_2560_ = 0;
struct lean_results_1 _res = {v___x_2559_, v_tag_2560_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2590_; 
lean_del_object(v___x_2546_);
lean_dec(v_a_2544_);
lean_dec_ref(v_expr_2511_);
v_tag_2590_ = 1;
struct lean_results_1 _res = {v___y_2551_, v_tag_2590_};
return _res;
}
}
}
else
{
uint8_t v_tag_2592_; 
lean_dec(v___y_2542_);
lean_dec_ref_known(v___x_2538_, 2);
lean_dec(v___y_2533_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2592_ = 0;
struct lean_results_1 _res = {v___x_2541_, v_tag_2592_};
return _res;
}
}
else
{
uint8_t v_tag_2593_; 
lean_dec_ref_known(v___x_2538_, 2);
lean_dec(v___y_2533_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2593_ = 1;
struct lean_results_1 _res = {v___y_2542_, v_tag_2593_};
return _res;
}
}
else
{
uint8_t v_tag_2594_; 
lean_dec(v___y_2524_);
lean_dec(v___y_2522_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2594_ = 1;
struct lean_results_1 _res = {v___y_2533_, v_tag_2594_};
return _res;
}
}
}
else
{
uint8_t v_tag_2596_; 
lean_dec(v___y_2524_);
lean_dec(v___y_2522_);
lean_del_object(v___x_2520_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2596_ = 1;
struct lean_results_1 _res = {v___y_2527_, v_tag_2596_};
return _res;
}
}
else
{
uint8_t v_tag_2597_; 
lean_dec(v___y_2522_);
lean_del_object(v___x_2520_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2597_ = 1;
struct lean_results_1 _res = {v___y_2524_, v_tag_2597_};
return _res;
}
}
else
{
uint8_t v_tag_2598_; 
lean_del_object(v___x_2520_);
lean_dec(v_a_2518_);
lean_dec_ref(v_expr_2511_);
v_tag_2598_ = 1;
struct lean_results_1 _res = {v___y_2522_, v_tag_2598_};
return _res;
}
}
}
else
{
lean_object* v_a_2600_; uint8_t v_tag_2601_; 
lean_dec_ref(v_expr_2511_);
v_a_2600_ = lean_ctor_get(v___x_2517_, 0);
lean_inc(v_a_2600_);
lean_dec_ref_known(v___x_2517_, 1);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v_a_2600_, v_tag_2601_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceToFunction_x3f___boxed(lean_object* v_expr_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_){
_start:
{
lean_object* v_res_2608_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceToFunction_x3f(v_expr_2602_, v_a_2603_, v_a_2604_, v_a_2605_, v_a_2606_);
v_res_2608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2608_, 0, _res.v0);
}
lean_dec(v_a_2606_);
lean_dec_ref(v_a_2605_);
lean_dec(v_a_2604_);
lean_dec_ref(v_a_2603_);
return v_res_2608_;
}
}
static lean_object* _init_l_Lean_Meta_coerceToSort_x3f___closed__4(void){
_start:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2616_ = ((lean_object*)(l_Lean_Meta_coerceToSort_x3f___closed__3));
v___x_2617_ = l_Lean_stringToMessageData(v___x_2616_);
return v___x_2617_;
}
}
static lean_object* _init_l_Lean_Meta_coerceToSort_x3f___closed__6(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = ((lean_object*)(l_Lean_Meta_coerceToSort_x3f___closed__5));
v___x_2620_ = l_Lean_stringToMessageData(v___x_2619_);
return v___x_2620_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceToSort_x3f(lean_object* v_expr_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_){
_start:
{
lean_object* v___x_2627_; 
lean_inc_ref(v_expr_2621_);
v___x_2627_ = lean_infer_type(v_expr_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
if (lean_ptr_tag(v___x_2627_) == 0)
{
lean_object* v_a_2628_; lean_object* v___x_2630_; uint8_t v_isShared_2631_; uint8_t v_isSharedCheck_2706_; 
v_a_2628_ = lean_ctor_get(v___x_2627_, 0);
v_isSharedCheck_2706_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2630_ = v___x_2627_;
v_isShared_2631_ = v_isSharedCheck_2706_;
goto v_resetjp_2629_;
}
else
{
lean_inc(v_a_2628_);
lean_dec(v___x_2627_);
v___x_2630_ = lean_box(0);
v_isShared_2631_ = v_isSharedCheck_2706_;
goto v_resetjp_2629_;
}
v_resetjp_2629_:
{
lean_object* v___y_2632_; uint8_t v___y_2633_; 
lean_inc(v_a_2628_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_2628_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2632_ = _res.v0;
v___y_2633_ = _res.v1;
}
if (v___y_2633_ == 0)
{
lean_object* v___y_2634_; uint8_t v___y_2635_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2634_ = _res.v0;
v___y_2635_ = _res.v1;
}
if (v___y_2635_ == 0)
{
lean_object* v___x_2636_; lean_object* v___x_2638_; 
lean_inc(v___y_2634_);
v___x_2636_ = l_Lean_mkSort(v___y_2634_);
if (v_isShared_2631_ == 0)
{
lean_ctor_set_tag(v___x_2630_, 1);
lean_ctor_set(v___x_2630_, 0, v___x_2636_);
v___x_2638_ = v___x_2630_;
goto v_reusejp_2637_;
}
else
{
lean_object* v_reuseFailAlloc_2703_; 
v_reuseFailAlloc_2703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2703_, 0, v___x_2636_);
v___x_2638_ = v_reuseFailAlloc_2703_;
goto v_reusejp_2637_;
}
v_reusejp_2637_:
{
uint8_t v___x_2639_; lean_object* v___x_2640_; lean_object* v___y_2641_; uint8_t v___y_2642_; 
v___x_2639_ = 0;
v___x_2640_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_2638_, v___x_2639_, v___x_2640_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2641_ = _res.v0;
v___y_2642_ = _res.v1;
}
if (v___y_2642_ == 0)
{
lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___x_2649_; lean_object* v___y_2650_; uint8_t v___y_2651_; 
v___x_2643_ = ((lean_object*)(l_Lean_Meta_coerceToSort_x3f___closed__1));
v___x_2644_ = lean_box(0);
v___x_2645_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2645_, 0, v___y_2634_);
lean_ctor_set(v___x_2645_, 1, v___x_2644_);
v___x_2646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2646_, 0, v___y_2632_);
lean_ctor_set(v___x_2646_, 1, v___x_2645_);
lean_inc_ref(v___x_2646_);
v___x_2647_ = l_Lean_Expr_const___override(v___x_2643_, v___x_2646_);
lean_inc(v___y_2641_);
lean_inc(v_a_2628_);
v___x_2648_ = l_Lean_mkAppB(v___x_2647_, v_a_2628_, v___y_2641_);
v___x_2649_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2648_, v___x_2649_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2650_ = _res.v0;
v___y_2651_ = _res.v1;
}
if (v___y_2651_ == 0)
{
if (lean_obj_tag(v___y_2650_) == 1)
{
lean_object* v_a_2652_; lean_object* v___x_2654_; uint8_t v_isShared_2655_; uint8_t v_isSharedCheck_2699_; 
v_a_2652_ = lean_ctor_get(v___y_2650_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___y_2650_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2654_ = v___y_2650_;
v_isShared_2655_ = v_isSharedCheck_2699_;
goto v_resetjp_2653_;
}
else
{
lean_inc(v_a_2652_);
lean_dec(v___y_2650_);
v___x_2654_ = lean_box(0);
v_isShared_2655_ = v_isSharedCheck_2699_;
goto v_resetjp_2653_;
}
v_resetjp_2653_:
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___y_2659_; uint8_t v___y_2660_; 
v___x_2656_ = ((lean_object*)(l_Lean_Meta_coerceToSort_x3f___closed__2));
v___x_2657_ = l_Lean_Expr_const___override(v___x_2656_, v___x_2646_);
lean_inc_ref(v_expr_2621_);
lean_inc(v_a_2652_);
v___x_2658_ = l_Lean_mkApp4(v___x_2657_, v_a_2628_, v___y_2641_, v_a_2652_, v_expr_2621_);
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v___x_2658_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
if (v___y_2660_ == 0)
{
lean_object* v_fst_2661_; lean_object* v___x_2663_; uint8_t v_isShared_2664_; uint8_t v_isSharedCheck_2696_; 
v_fst_2661_ = lean_ctor_get(v___y_2659_, 0);
v_isSharedCheck_2696_ = !lean_is_exclusive(v___y_2659_);
if (v_isSharedCheck_2696_ == 0)
{
lean_object* v_unused_2697_; 
v_unused_2697_ = lean_ctor_get(v___y_2659_, 1);
lean_dec(v_unused_2697_);
v___x_2663_ = v___y_2659_;
v_isShared_2664_ = v_isSharedCheck_2696_;
goto v_resetjp_2662_;
}
else
{
lean_inc(v_fst_2661_);
lean_dec(v___y_2659_);
v___x_2663_ = lean_box(0);
v_isShared_2664_ = v_isSharedCheck_2696_;
goto v_resetjp_2662_;
}
v_resetjp_2662_:
{
lean_object* v___x_2670_; 
lean_inc(v_fst_2661_);
v___x_2670_ = lean_infer_type(v_fst_2661_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
if (lean_ptr_tag(v___x_2670_) == 0)
{
lean_object* v_a_2671_; lean_object* v___x_2672_; 
v_a_2671_ = lean_ctor_get(v___x_2670_, 0);
lean_inc(v_a_2671_);
lean_dec_ref_known(v___x_2670_, 1);
v___x_2672_ = lean_whnf(v_a_2671_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
if (lean_ptr_tag(v___x_2672_) == 0)
{
lean_object* v_a_2673_; uint8_t v___x_2674_; 
v_a_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_a_2673_);
lean_dec_ref_known(v___x_2672_, 1);
v___x_2674_ = l_Lean_Expr_isSort(v_a_2673_);
lean_dec(v_a_2673_);
if (v___x_2674_ == 0)
{
lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2678_; 
lean_del_object(v___x_2654_);
v___x_2675_ = lean_obj_once(&l_Lean_Meta_coerceToFunction_x3f___closed__4, &l_Lean_Meta_coerceToFunction_x3f___closed__4_once, _init_l_Lean_Meta_coerceToFunction_x3f___closed__4);
v___x_2676_ = l_Lean_indentExpr(v_expr_2621_);
if (v_isShared_2664_ == 0)
{
lean_ctor_set_tag(v___x_2663_, 8);
lean_ctor_set(v___x_2663_, 1, v___x_2676_);
lean_ctor_set(v___x_2663_, 0, v___x_2675_);
v___x_2678_ = v___x_2663_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2691_; 
v_reuseFailAlloc_2691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2691_, 0, v___x_2675_);
lean_ctor_set(v_reuseFailAlloc_2691_, 1, v___x_2676_);
v___x_2678_ = v_reuseFailAlloc_2691_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___y_2688_; uint8_t v___y_2689_; uint8_t v_tag_2690_; 
v___x_2679_ = lean_obj_once(&l_Lean_Meta_coerceToSort_x3f___closed__4, &l_Lean_Meta_coerceToSort_x3f___closed__4_once, _init_l_Lean_Meta_coerceToSort_x3f___closed__4);
v___x_2680_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2678_);
lean_ctor_set(v___x_2680_, 1, v___x_2679_);
v___x_2681_ = l_Lean_indentExpr(v_fst_2661_);
v___x_2682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2682_, 0, v___x_2680_);
lean_ctor_set(v___x_2682_, 1, v___x_2681_);
v___x_2683_ = lean_obj_once(&l_Lean_Meta_coerceToSort_x3f___closed__6, &l_Lean_Meta_coerceToSort_x3f___closed__6_once, _init_l_Lean_Meta_coerceToSort_x3f___closed__6);
v___x_2684_ = l_Lean_indentExpr(v_a_2652_);
v___x_2685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2683_);
lean_ctor_set(v___x_2685_, 1, v___x_2684_);
v___x_2686_ = l_Lean_MessageData_hint_x27(v___x_2685_);
v___x_2687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2687_, 0, v___x_2682_);
lean_ctor_set(v___x_2687_, 1, v___x_2686_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_coerceSimpleRecordingNames_x3f_spec__0___redArg(v___x_2687_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
v_tag_2690_ = 1;
struct lean_results_1 _res = {v___y_2688_, v_tag_2690_};
return _res;
}
}
else
{
lean_del_object(v___x_2663_);
lean_dec(v_a_2652_);
lean_dec_ref(v_expr_2621_);
goto v___jp_2665_;
}
}
else
{
lean_object* v_a_2692_; uint8_t v_tag_2693_; 
lean_del_object(v___x_2663_);
lean_dec(v_fst_2661_);
lean_del_object(v___x_2654_);
lean_dec(v_a_2652_);
lean_dec_ref(v_expr_2621_);
v_a_2692_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_a_2692_);
lean_dec_ref_known(v___x_2672_, 1);
v_tag_2693_ = 1;
struct lean_results_1 _res = {v_a_2692_, v_tag_2693_};
return _res;
}
}
else
{
lean_object* v_a_2694_; uint8_t v_tag_2695_; 
lean_del_object(v___x_2663_);
lean_dec(v_fst_2661_);
lean_del_object(v___x_2654_);
lean_dec(v_a_2652_);
lean_dec_ref(v_expr_2621_);
v_a_2694_ = lean_ctor_get(v___x_2670_, 0);
lean_inc(v_a_2694_);
lean_dec_ref_known(v___x_2670_, 1);
v_tag_2695_ = 1;
struct lean_results_1 _res = {v_a_2694_, v_tag_2695_};
return _res;
}
v___jp_2665_:
{
lean_object* v___x_2667_; 
if (v_isShared_2655_ == 0)
{
lean_ctor_set(v___x_2654_, 0, v_fst_2661_);
v___x_2667_ = v___x_2654_;
goto v_reusejp_2666_;
}
else
{
lean_object* v_reuseFailAlloc_2669_; 
v_reuseFailAlloc_2669_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2669_, 0, v_fst_2661_);
v___x_2667_ = v_reuseFailAlloc_2669_;
goto v_reusejp_2666_;
}
v_reusejp_2666_:
{
uint8_t v_tag_2668_; 
v_tag_2668_ = 0;
struct lean_results_1 _res = {v___x_2667_, v_tag_2668_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2698_; 
lean_del_object(v___x_2654_);
lean_dec(v_a_2652_);
lean_dec_ref(v_expr_2621_);
v_tag_2698_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2698_};
return _res;
}
}
}
else
{
uint8_t v_tag_2700_; 
lean_dec(v___y_2650_);
lean_dec_ref_known(v___x_2646_, 2);
lean_dec(v___y_2641_);
lean_dec(v_a_2628_);
lean_dec_ref(v_expr_2621_);
v_tag_2700_ = 0;
struct lean_results_1 _res = {v___x_2649_, v_tag_2700_};
return _res;
}
}
else
{
uint8_t v_tag_2701_; 
lean_dec_ref_known(v___x_2646_, 2);
lean_dec(v___y_2641_);
lean_dec(v_a_2628_);
lean_dec_ref(v_expr_2621_);
v_tag_2701_ = 1;
struct lean_results_1 _res = {v___y_2650_, v_tag_2701_};
return _res;
}
}
else
{
uint8_t v_tag_2702_; 
lean_dec(v___y_2634_);
lean_dec(v___y_2632_);
lean_dec(v_a_2628_);
lean_dec_ref(v_expr_2621_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2641_, v_tag_2702_};
return _res;
}
}
}
else
{
uint8_t v_tag_2704_; 
lean_dec(v___y_2632_);
lean_del_object(v___x_2630_);
lean_dec(v_a_2628_);
lean_dec_ref(v_expr_2621_);
v_tag_2704_ = 1;
struct lean_results_1 _res = {v___y_2634_, v_tag_2704_};
return _res;
}
}
else
{
uint8_t v_tag_2705_; 
lean_del_object(v___x_2630_);
lean_dec(v_a_2628_);
lean_dec_ref(v_expr_2621_);
v_tag_2705_ = 1;
struct lean_results_1 _res = {v___y_2632_, v_tag_2705_};
return _res;
}
}
}
else
{
lean_object* v_a_2707_; uint8_t v_tag_2708_; 
lean_dec_ref(v_expr_2621_);
v_a_2707_ = lean_ctor_get(v___x_2627_, 0);
lean_inc(v_a_2707_);
lean_dec_ref_known(v___x_2627_, 1);
v_tag_2708_ = 1;
struct lean_results_1 _res = {v_a_2707_, v_tag_2708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceToSort_x3f___boxed(lean_object* v_expr_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v_res_2715_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceToSort_x3f(v_expr_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_);
v_res_2715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2715_, 0, _res.v0);
}
lean_dec(v_a_2713_);
lean_dec_ref(v_a_2712_);
lean_dec(v_a_2711_);
lean_dec_ref(v_a_2710_);
return v_res_2715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(lean_object* v_e_2716_, lean_object* v___y_2717_){
_start:
{
uint8_t v___x_2719_; 
v___x_2719_ = l_Lean_Expr_hasMVar(v_e_2716_);
if (v___x_2719_ == 0)
{
uint8_t v_tag_2720_; 
v_tag_2720_ = 0;
struct lean_results_1 _res = {v_e_2716_, v_tag_2720_};
return _res;
}
else
{
lean_object* v___x_2721_; lean_object* v_mctx_2722_; lean_object* v___x_2723_; lean_object* v_fst_2724_; lean_object* v_snd_2725_; lean_object* v___x_2726_; lean_object* v_cache_2727_; lean_object* v_zetaDeltaFVarIds_2728_; lean_object* v_postponed_2729_; lean_object* v_diag_2730_; lean_object* v___x_2732_; uint8_t v_isShared_2733_; uint8_t v_isSharedCheck_2739_; 
v___x_2721_ = lean_st_ref_get(v___y_2717_);
v_mctx_2722_ = lean_ctor_get(v___x_2721_, 0);
lean_inc_ref(v_mctx_2722_);
lean_dec(v___x_2721_);
v___x_2723_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2716_, v_mctx_2722_);
v_fst_2724_ = lean_ctor_get(v___x_2723_, 0);
lean_inc(v_fst_2724_);
v_snd_2725_ = lean_ctor_get(v___x_2723_, 1);
lean_inc(v_snd_2725_);
lean_dec_ref(v___x_2723_);
v___x_2726_ = lean_st_ref_take(v___y_2717_);
v_cache_2727_ = lean_ctor_get(v___x_2726_, 1);
v_zetaDeltaFVarIds_2728_ = lean_ctor_get(v___x_2726_, 2);
v_postponed_2729_ = lean_ctor_get(v___x_2726_, 3);
v_diag_2730_ = lean_ctor_get(v___x_2726_, 4);
v_isSharedCheck_2739_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2739_ == 0)
{
lean_object* v_unused_2740_; 
v_unused_2740_ = lean_ctor_get(v___x_2726_, 0);
lean_dec(v_unused_2740_);
v___x_2732_ = v___x_2726_;
v_isShared_2733_ = v_isSharedCheck_2739_;
goto v_resetjp_2731_;
}
else
{
lean_inc(v_diag_2730_);
lean_inc(v_postponed_2729_);
lean_inc(v_zetaDeltaFVarIds_2728_);
lean_inc(v_cache_2727_);
lean_dec(v___x_2726_);
v___x_2732_ = lean_box(0);
v_isShared_2733_ = v_isSharedCheck_2739_;
goto v_resetjp_2731_;
}
v_resetjp_2731_:
{
lean_object* v___x_2735_; 
if (v_isShared_2733_ == 0)
{
lean_ctor_set(v___x_2732_, 0, v_snd_2725_);
v___x_2735_ = v___x_2732_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2738_; 
v_reuseFailAlloc_2738_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2738_, 0, v_snd_2725_);
lean_ctor_set(v_reuseFailAlloc_2738_, 1, v_cache_2727_);
lean_ctor_set(v_reuseFailAlloc_2738_, 2, v_zetaDeltaFVarIds_2728_);
lean_ctor_set(v_reuseFailAlloc_2738_, 3, v_postponed_2729_);
lean_ctor_set(v_reuseFailAlloc_2738_, 4, v_diag_2730_);
v___x_2735_ = v_reuseFailAlloc_2738_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
lean_object* v___x_2736_; uint8_t v_tag_2737_; 
v___x_2736_ = lean_st_ref_put(v___y_2717_, v___x_2735_);
v_tag_2737_ = 0;
struct lean_results_1 _res = {v_fst_2724_, v_tag_2737_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg___boxed(lean_object* v_e_2741_, lean_object* v___y_2742_, lean_object* v___y_2743_){
_start:
{
lean_object* v_res_2744_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_e_2741_, v___y_2742_);
v_res_2744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2744_, 0, _res.v0);
}
lean_dec(v___y_2742_);
return v_res_2744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0(lean_object* v_e_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_e_2745_, v___y_2747_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___boxed(lean_object* v_e_2753_, lean_object* v___y_2754_, lean_object* v___y_2755_, lean_object* v___y_2756_, lean_object* v___y_2757_, lean_object* v___y_2758_){
_start:
{
lean_object* v_res_2759_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0(v_e_2753_, v___y_2754_, v___y_2755_, v___y_2756_, v___y_2757_);
v_res_2759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2759_, 0, _res.v0);
}
lean_dec(v___y_2757_);
lean_dec_ref(v___y_2756_);
lean_dec(v___y_2755_);
lean_dec_ref(v___y_2754_);
return v_res_2759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isTypeApp_x3f(lean_object* v_type_2760_, lean_object* v_a_2761_, lean_object* v_a_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v___y_2767_; lean_object* v___x_2788_; uint8_t v_transparency_2789_; uint8_t v___x_2790_; uint8_t v___x_2791_; 
v___x_2788_ = l_Lean_Meta_Context_config(v_a_2761_);
v_transparency_2789_ = lean_ctor_get_uint8(v___x_2788_, 9);
lean_dec_ref(v___x_2788_);
v___x_2790_ = 2;
v___x_2791_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2789_, v___x_2790_);
if (v___x_2791_ == 0)
{
lean_object* v_keyedConfig_2792_; uint8_t v_trackZetaDelta_2793_; lean_object* v_zetaDeltaSet_2794_; lean_object* v_lctx_2795_; lean_object* v_localInstances_2796_; lean_object* v_defEqCtx_x3f_2797_; lean_object* v_synthPendingDepth_2798_; lean_object* v_customCanUnfoldPredicate_x3f_2799_; uint8_t v_univApprox_2800_; uint8_t v_inTypeClassResolution_2801_; uint8_t v_cacheInferType_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; 
v_keyedConfig_2792_ = lean_ctor_get(v_a_2761_, 0);
v_trackZetaDelta_2793_ = lean_ctor_get_uint8(v_a_2761_, sizeof(void*)*7);
v_zetaDeltaSet_2794_ = lean_ctor_get(v_a_2761_, 1);
v_lctx_2795_ = lean_ctor_get(v_a_2761_, 2);
v_localInstances_2796_ = lean_ctor_get(v_a_2761_, 3);
v_defEqCtx_x3f_2797_ = lean_ctor_get(v_a_2761_, 4);
v_synthPendingDepth_2798_ = lean_ctor_get(v_a_2761_, 5);
v_customCanUnfoldPredicate_x3f_2799_ = lean_ctor_get(v_a_2761_, 6);
v_univApprox_2800_ = lean_ctor_get_uint8(v_a_2761_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2801_ = lean_ctor_get_uint8(v_a_2761_, sizeof(void*)*7 + 2);
v_cacheInferType_2802_ = lean_ctor_get_uint8(v_a_2761_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2792_);
v___x_2803_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2790_, v_keyedConfig_2792_);
lean_inc(v_customCanUnfoldPredicate_x3f_2799_);
lean_inc(v_synthPendingDepth_2798_);
lean_inc(v_defEqCtx_x3f_2797_);
lean_inc_ref(v_localInstances_2796_);
lean_inc_ref(v_lctx_2795_);
lean_inc(v_zetaDeltaSet_2794_);
v___x_2804_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2804_, 0, v___x_2803_);
lean_ctor_set(v___x_2804_, 1, v_zetaDeltaSet_2794_);
lean_ctor_set(v___x_2804_, 2, v_lctx_2795_);
lean_ctor_set(v___x_2804_, 3, v_localInstances_2796_);
lean_ctor_set(v___x_2804_, 4, v_defEqCtx_x3f_2797_);
lean_ctor_set(v___x_2804_, 5, v_synthPendingDepth_2798_);
lean_ctor_set(v___x_2804_, 6, v_customCanUnfoldPredicate_x3f_2799_);
lean_ctor_set_uint8(v___x_2804_, sizeof(void*)*7, v_trackZetaDelta_2793_);
lean_ctor_set_uint8(v___x_2804_, sizeof(void*)*7 + 1, v_univApprox_2800_);
lean_ctor_set_uint8(v___x_2804_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2801_);
lean_ctor_set_uint8(v___x_2804_, sizeof(void*)*7 + 3, v_cacheInferType_2802_);
v___x_2805_ = lean_whnf(v_type_2760_, v___x_2804_, v_a_2762_, v_a_2763_, v_a_2764_);
lean_dec_ref_known(v___x_2804_, 7);
v___y_2767_ = v___x_2805_;
goto v___jp_2766_;
}
else
{
lean_object* v___x_2806_; 
v___x_2806_ = lean_whnf(v_type_2760_, v_a_2761_, v_a_2762_, v_a_2763_, v_a_2764_);
v___y_2767_ = v___x_2806_;
goto v___jp_2766_;
}
v___jp_2766_:
{
if (lean_ptr_tag(v___y_2767_) == 0)
{
lean_object* v_a_2768_; lean_object* v___x_2770_; uint8_t v_isShared_2771_; uint8_t v_isSharedCheck_2785_; 
v_a_2768_ = lean_ctor_get(v___y_2767_, 0);
v_isSharedCheck_2785_ = !lean_is_exclusive(v___y_2767_);
if (v_isSharedCheck_2785_ == 0)
{
v___x_2770_ = v___y_2767_;
v_isShared_2771_ = v_isSharedCheck_2785_;
goto v_resetjp_2769_;
}
else
{
lean_inc(v_a_2768_);
lean_dec(v___y_2767_);
v___x_2770_ = lean_box(0);
v_isShared_2771_ = v_isSharedCheck_2785_;
goto v_resetjp_2769_;
}
v_resetjp_2769_:
{
if (lean_obj_tag(v_a_2768_) == 5)
{
lean_object* v_fn_2772_; lean_object* v_arg_2773_; lean_object* v___y_2774_; uint8_t v___y_2775_; lean_object* v___y_2776_; uint8_t v___y_2777_; lean_object* v___x_2778_; lean_object* v___x_2780_; 
v_fn_2772_ = lean_ctor_get(v_a_2768_, 0);
lean_inc_ref(v_fn_2772_);
v_arg_2773_ = lean_ctor_get(v_a_2768_, 1);
lean_inc_ref(v_arg_2773_);
lean_dec_ref_known(v_a_2768_, 2);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_fn_2772_, v_a_2762_);
v___y_2774_ = _res.v0;
v___y_2775_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_arg_2773_, v_a_2762_);
v___y_2776_ = _res.v0;
v___y_2777_ = _res.v1;
}
v___x_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2778_, 0, v___y_2774_);
lean_ctor_set(v___x_2778_, 1, v___y_2776_);
if (v_isShared_2771_ == 0)
{
lean_ctor_set_tag(v___x_2770_, 1);
lean_ctor_set(v___x_2770_, 0, v___x_2778_);
v___x_2780_ = v___x_2770_;
goto v_reusejp_2779_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2778_);
v___x_2780_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2779_;
}
v_reusejp_2779_:
{
uint8_t v_tag_2781_; 
v_tag_2781_ = 0;
struct lean_results_1 _res = {v___x_2780_, v_tag_2781_};
return _res;
}
}
else
{
lean_object* v___x_2783_; uint8_t v_tag_2784_; 
lean_del_object(v___x_2770_);
lean_dec(v_a_2768_);
v___x_2783_ = lean_box(0);
v_tag_2784_ = 0;
struct lean_results_1 _res = {v___x_2783_, v_tag_2784_};
return _res;
}
}
}
else
{
lean_object* v_a_2786_; uint8_t v_tag_2787_; 
v_a_2786_ = lean_ctor_get(v___y_2767_, 0);
lean_inc(v_a_2786_);
lean_dec_ref_known(v___y_2767_, 1);
v_tag_2787_ = 1;
struct lean_results_1 _res = {v_a_2786_, v_tag_2787_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isTypeApp_x3f___boxed(lean_object* v_type_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_){
_start:
{
lean_object* v_res_2813_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeApp_x3f(v_type_2807_, v_a_2808_, v_a_2809_, v_a_2810_, v_a_2811_);
v_res_2813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2813_, 0, _res.v0);
}
lean_dec(v_a_2811_);
lean_dec_ref(v_a_2810_);
lean_dec(v_a_2809_);
lean_dec_ref(v_a_2808_);
return v_res_2813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMonadApp(lean_object* v_type_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_){
_start:
{
lean_object* v___y_2820_; uint8_t v___y_2821_; 
{
struct lean_results_1 _res = l_Lean_Meta_isTypeApp_x3f(v_type_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_);
v___y_2820_ = _res.v0;
v___y_2821_ = _res.v1;
}
if (v___y_2821_ == 0)
{
if (lean_obj_tag(v___y_2820_) == 1)
{
lean_object* v_val_2822_; lean_object* v_fst_2823_; lean_object* v___y_2824_; uint8_t v___y_2825_; 
v_val_2822_ = lean_ctor_get(v___y_2820_, 0);
lean_inc(v_val_2822_);
lean_dec_ref_known(v___y_2820_, 1);
v_fst_2823_ = lean_ctor_get(v_val_2822_, 0);
lean_inc(v_fst_2823_);
lean_dec(v_val_2822_);
{
struct lean_results_1 _res = l_Lean_Meta_isMonad_x3f(v_fst_2823_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_);
v___y_2824_ = _res.v0;
v___y_2825_ = _res.v1;
}
if (v___y_2825_ == 0)
{
if (!lean_is_scalar(v___y_2824_))
{
uint8_t v___x_2829_; uint8_t v_tag_2830_; lean_object* v___x_2831_; 
lean_dec_ref_known(v___y_2824_, 1);
v___x_2829_ = 1;
v_tag_2830_ = 0;
v___x_2831_ = lean_box(v___x_2829_);
struct lean_results_1 _res = {v___x_2831_, v_tag_2830_};
return _res;
}
else
{
uint8_t v___x_2826_; uint8_t v_tag_2827_; lean_object* v___x_2828_; 
v___x_2826_ = 0;
v_tag_2827_ = 0;
v___x_2828_ = lean_box(v___x_2826_);
struct lean_results_1 _res = {v___x_2828_, v_tag_2827_};
return _res;
}
}
else
{
uint8_t v_tag_2832_; 
v_tag_2832_ = 1;
struct lean_results_1 _res = {v___y_2824_, v_tag_2832_};
return _res;
}
}
else
{
uint8_t v___x_2833_; uint8_t v_tag_2834_; lean_object* v___x_2835_; 
lean_dec(v___y_2820_);
v___x_2833_ = 0;
v_tag_2834_ = 0;
v___x_2835_ = lean_box(v___x_2833_);
struct lean_results_1 _res = {v___x_2835_, v_tag_2834_};
return _res;
}
}
else
{
uint8_t v_tag_2836_; 
v_tag_2836_ = 1;
struct lean_results_1 _res = {v___y_2820_, v_tag_2836_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMonadApp___boxed(lean_object* v_type_2837_, lean_object* v_a_2838_, lean_object* v_a_2839_, lean_object* v_a_2840_, lean_object* v_a_2841_, lean_object* v_a_2842_){
_start:
{
lean_object* v_res_2843_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMonadApp(v_type_2837_, v_a_2838_, v_a_2839_, v_a_2840_, v_a_2841_);
v_res_2843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2843_, 0, _res.v0);
}
lean_dec(v_a_2841_);
lean_dec_ref(v_a_2840_);
lean_dec(v_a_2839_);
lean_dec_ref(v_a_2838_);
return v_res_2843_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0(lean_object* v_opts_2844_, lean_object* v_opt_2845_){
_start:
{
lean_object* v_name_2846_; lean_object* v_defValue_2847_; lean_object* v_map_2848_; lean_object* v___x_2849_; 
v_name_2846_ = lean_ctor_get(v_opt_2845_, 0);
v_defValue_2847_ = lean_ctor_get(v_opt_2845_, 1);
v_map_2848_ = lean_ctor_get(v_opts_2844_, 0);
v___x_2849_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_2848_, v_name_2846_);
if (!lean_is_scalar(v___x_2849_))
{
lean_object* v_val_2851_; 
v_val_2851_ = lean_ctor_get(v___x_2849_, 0);
lean_inc(v_val_2851_);
lean_dec_ref_known(v___x_2849_, 1);
if (lean_obj_tag(v_val_2851_) == 1)
{
uint8_t v_v_2852_; 
v_v_2852_ = lean_ctor_get_uint8(v_val_2851_, 0);
lean_dec_ref_known(v_val_2851_, 0);
return v_v_2852_;
}
else
{
uint8_t v___x_2853_; 
lean_dec(v_val_2851_);
v___x_2853_ = lean_unbox(v_defValue_2847_);
return v___x_2853_;
}
}
else
{
uint8_t v___x_2850_; 
v___x_2850_ = lean_unbox(v_defValue_2847_);
return v___x_2850_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0___boxed(lean_object* v_opts_2854_, lean_object* v_opt_2855_){
_start:
{
uint8_t v_res_2856_; lean_object* v_r_2857_; 
v_res_2856_ = l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0(v_opts_2854_, v_opt_2855_);
lean_dec_ref(v_opt_2855_);
lean_dec_ref(v_opts_2854_);
v_r_2857_ = lean_box(v_res_2856_);
return v_r_2857_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceMonadLift_x3f___lam__0(lean_object* v_x_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_){
_start:
{
lean_object* v___x_2866_; uint8_t v_tag_2867_; 
v___x_2866_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___lam__0___closed__0));
v_tag_2867_ = 0;
struct lean_results_1 _res = {v___x_2866_, v_tag_2867_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceMonadLift_x3f___lam__0___boxed(lean_object* v_x_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_){
_start:
{
lean_object* v_res_2874_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_x_2868_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_);
v_res_2874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2874_, 0, _res.v0);
}
lean_dec(v___y_2872_);
lean_dec_ref(v___y_2871_);
lean_dec(v___y_2870_);
lean_dec_ref(v___y_2869_);
lean_dec_ref(v_x_2868_);
return v_res_2874_;
}
}
static lean_object* _init_l_Lean_Meta_coerceMonadLift_x3f___closed__6(void){
_start:
{
lean_object* v___x_2884_; lean_object* v___x_2885_; 
v___x_2884_ = lean_unsigned_to_nat(0u);
v___x_2885_ = l_Lean_mkBVar(v___x_2884_);
return v___x_2885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceMonadLift_x3f(lean_object* v_e_2897_, lean_object* v_expectedType_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_){
_start:
{
lean_object* v_a_2905_; lean_object* v___y_2913_; lean_object* v___y_2917_; uint8_t v___y_2918_; lean_object* v___x_2919_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_expectedType_2898_, v_a_2900_);
v___y_2917_ = _res.v0;
v___y_2918_ = _res.v1;
}
lean_inc_ref(v_e_2897_);
v___x_2919_ = lean_infer_type(v_e_2897_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_3159_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
v_isSharedCheck_3159_ = !lean_is_exclusive(v___x_2919_);
if (v_isSharedCheck_3159_ == 0)
{
v___x_2922_ = v___x_2919_;
v_isShared_2923_ = v_isSharedCheck_3159_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_a_2920_);
lean_dec(v___x_2919_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_3159_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v___y_2924_; uint8_t v___y_2925_; lean_object* v___y_2926_; uint8_t v___y_2927_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_isTypeApp_x3f_spec__0___redArg(v_a_2920_, v_a_2900_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
lean_inc(v___y_2917_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeApp_x3f(v___y_2917_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2926_ = _res.v0;
v___y_2927_ = _res.v1;
}
if (v___y_2927_ == 0)
{
if (lean_obj_tag(v___y_2926_) == 1)
{
lean_object* v_val_2928_; lean_object* v___x_2930_; uint8_t v_isShared_2931_; uint8_t v_isSharedCheck_3155_; 
v_val_2928_ = lean_ctor_get(v___y_2926_, 0);
v_isSharedCheck_3155_ = !lean_is_exclusive(v___y_2926_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_2930_ = v___y_2926_;
v_isShared_2931_ = v_isSharedCheck_3155_;
goto v_resetjp_2929_;
}
else
{
lean_inc(v_val_2928_);
lean_dec(v___y_2926_);
v___x_2930_ = lean_box(0);
v_isShared_2931_ = v_isSharedCheck_3155_;
goto v_resetjp_2929_;
}
v_resetjp_2929_:
{
lean_object* v_fst_2932_; lean_object* v_snd_2933_; lean_object* v___x_2935_; uint8_t v_isShared_2936_; uint8_t v_isSharedCheck_3154_; 
v_fst_2932_ = lean_ctor_get(v_val_2928_, 0);
v_snd_2933_ = lean_ctor_get(v_val_2928_, 1);
v_isSharedCheck_3154_ = !lean_is_exclusive(v_val_2928_);
if (v_isSharedCheck_3154_ == 0)
{
v___x_2935_ = v_val_2928_;
v_isShared_2936_ = v_isSharedCheck_3154_;
goto v_resetjp_2934_;
}
else
{
lean_inc(v_snd_2933_);
lean_inc(v_fst_2932_);
lean_dec(v_val_2928_);
v___x_2935_ = lean_box(0);
v_isShared_2936_ = v_isSharedCheck_3154_;
goto v_resetjp_2934_;
}
v_resetjp_2934_:
{
lean_object* v___y_2937_; uint8_t v___y_2938_; 
lean_inc(v___y_2924_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeApp_x3f(v___y_2924_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2937_ = _res.v0;
v___y_2938_ = _res.v1;
}
if (v___y_2938_ == 0)
{
if (lean_obj_tag(v___y_2937_) == 1)
{
lean_object* v_val_2939_; lean_object* v___x_2941_; uint8_t v_isShared_2942_; uint8_t v_isSharedCheck_3150_; 
v_val_2939_ = lean_ctor_get(v___y_2937_, 0);
v_isSharedCheck_3150_ = !lean_is_exclusive(v___y_2937_);
if (v_isSharedCheck_3150_ == 0)
{
v___x_2941_ = v___y_2937_;
v_isShared_2942_ = v_isSharedCheck_3150_;
goto v_resetjp_2940_;
}
else
{
lean_inc(v_val_2939_);
lean_dec(v___y_2937_);
v___x_2941_ = lean_box(0);
v_isShared_2942_ = v_isSharedCheck_3150_;
goto v_resetjp_2940_;
}
v_resetjp_2940_:
{
lean_object* v_fst_2943_; lean_object* v_snd_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_3149_; 
v_fst_2943_ = lean_ctor_get(v_val_2939_, 0);
v_snd_2944_ = lean_ctor_get(v_val_2939_, 1);
v_isSharedCheck_3149_ = !lean_is_exclusive(v_val_2939_);
if (v_isSharedCheck_3149_ == 0)
{
v___x_2946_ = v_val_2939_;
v_isShared_2947_ = v_isSharedCheck_3149_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_snd_2944_);
lean_inc(v_fst_2943_);
lean_dec(v_val_2939_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_3149_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
lean_object* v___y_2948_; uint8_t v___y_2949_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v_a_2900_, v_a_2902_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
if (v___y_2949_ == 0)
{
lean_object* v___y_2950_; uint8_t v___y_2951_; 
lean_inc(v_fst_2932_);
lean_inc(v_fst_2943_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2943_, v_fst_2932_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2950_ = _res.v0;
v___y_2951_ = _res.v1;
}
if (v___y_2951_ == 0)
{
uint8_t v___x_2952_; 
v___x_2952_ = lean_unbox(v___y_2950_);
lean_dec(v___y_2950_);
if (v___x_2952_ == 0)
{
lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; 
lean_dec(v___y_2948_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2922_);
v___x_2953_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v_a_2901_);
v___x_2954_ = l_Lean_Meta_autoLift;
v___x_2955_ = l_Lean_Option_get___at___00Lean_Meta_coerceMonadLift_x3f_spec__0(v___x_2953_, v___x_2954_);
lean_dec_ref(v___x_2953_);
if (v___x_2955_ == 0)
{
lean_object* v___x_2956_; uint8_t v_tag_2957_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v___x_2956_ = lean_box(0);
v_tag_2957_ = 0;
struct lean_results_1 _res = {v___x_2956_, v_tag_2957_};
return _res;
}
else
{
lean_object* v___x_2958_; 
lean_inc(v_fst_2943_);
v___x_2958_ = lean_infer_type(v_fst_2943_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_2958_) == 0)
{
lean_object* v_a_2959_; lean_object* v___x_2960_; 
v_a_2959_ = lean_ctor_get(v___x_2958_, 0);
lean_inc(v_a_2959_);
lean_dec_ref_known(v___x_2958_, 1);
v___x_2960_ = lean_whnf(v_a_2959_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_2960_) == 0)
{
lean_object* v_a_2961_; 
v_a_2961_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_a_2961_);
lean_dec_ref_known(v___x_2960_, 1);
if (lean_obj_tag(v_a_2961_) == 7)
{
lean_object* v_binderType_2962_; 
v_binderType_2962_ = lean_ctor_get(v_a_2961_, 1);
if (lean_ptr_tag(v_binderType_2962_) == 3)
{
lean_object* v_body_2963_; 
v_body_2963_ = lean_ctor_get(v_a_2961_, 2);
if (lean_ptr_tag(v_body_2963_) == 3)
{
lean_object* v_u_2964_; lean_object* v_u_2965_; lean_object* v___x_2966_; 
lean_inc_ref(v_body_2963_);
lean_inc_ref(v_binderType_2962_);
lean_dec_ref_known(v_a_2961_, 3);
v_u_2964_ = lean_ctor_get(v_binderType_2962_, 0);
lean_inc(v_u_2964_);
lean_dec_ref_known(v_binderType_2962_, 1);
v_u_2965_ = lean_ctor_get(v_body_2963_, 0);
lean_inc(v_u_2965_);
lean_dec_ref_known(v_body_2963_, 1);
lean_inc(v_fst_2932_);
v___x_2966_ = lean_infer_type(v_fst_2932_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_2966_) == 0)
{
lean_object* v_a_2967_; lean_object* v___x_2968_; 
v_a_2967_ = lean_ctor_get(v___x_2966_, 0);
lean_inc(v_a_2967_);
lean_dec_ref_known(v___x_2966_, 1);
v___x_2968_ = lean_whnf(v_a_2967_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_2968_) == 0)
{
lean_object* v_a_2969_; 
v_a_2969_ = lean_ctor_get(v___x_2968_, 0);
lean_inc(v_a_2969_);
lean_dec_ref_known(v___x_2968_, 1);
if (lean_obj_tag(v_a_2969_) == 7)
{
lean_object* v_binderType_2970_; 
v_binderType_2970_ = lean_ctor_get(v_a_2969_, 1);
if (lean_ptr_tag(v_binderType_2970_) == 3)
{
lean_object* v_body_2971_; 
v_body_2971_ = lean_ctor_get(v_a_2969_, 2);
if (lean_ptr_tag(v_body_2971_) == 3)
{
lean_object* v_u_2972_; lean_object* v_u_2973_; lean_object* v___y_2974_; uint8_t v___y_2975_; 
lean_inc_ref(v_body_2971_);
lean_inc_ref(v_binderType_2970_);
lean_dec_ref_known(v_a_2969_, 3);
v_u_2972_ = lean_ctor_get(v_binderType_2970_, 0);
lean_inc(v_u_2972_);
lean_dec_ref_known(v_binderType_2970_, 1);
v_u_2973_ = lean_ctor_get(v_body_2971_, 0);
lean_inc(v_u_2973_);
lean_dec_ref_known(v_body_2971_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v_u_2964_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2974_ = _res.v0;
v___y_2975_ = _res.v1;
}
if (v___y_2975_ == 0)
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v_u_2972_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v___y_2978_; uint8_t v___y_2979_; 
lean_inc(v___y_2974_);
{
struct lean_results_1 _res = l_Lean_Meta_isLevelDefEq(v___y_2974_, v___y_2976_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
if (v___y_2979_ == 0)
{
uint8_t v___x_2980_; 
v___x_2980_ = lean_unbox(v___y_2978_);
lean_dec(v___y_2978_);
if (v___x_2980_ == 1)
{
lean_object* v___y_2981_; uint8_t v___y_2982_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v_u_2965_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2981_ = _res.v0;
v___y_2982_ = _res.v1;
}
if (v___y_2982_ == 0)
{
lean_object* v___y_2983_; uint8_t v___y_2984_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel(v_u_2973_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2983_ = _res.v0;
v___y_2984_ = _res.v1;
}
if (v___y_2984_ == 0)
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___x_2988_; 
v___x_2985_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___closed__1));
v___x_2986_ = lean_box(0);
if (v_isShared_2947_ == 0)
{
lean_ctor_set_tag(v___x_2946_, 1);
lean_ctor_set(v___x_2946_, 1, v___x_2986_);
lean_ctor_set(v___x_2946_, 0, v___y_2983_);
v___x_2988_ = v___x_2946_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v___y_2983_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v___x_2986_);
v___x_2988_ = v_reuseFailAlloc_3090_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
lean_object* v___x_2990_; 
if (v_isShared_2936_ == 0)
{
lean_ctor_set_tag(v___x_2935_, 1);
lean_ctor_set(v___x_2935_, 1, v___x_2988_);
lean_ctor_set(v___x_2935_, 0, v___y_2981_);
v___x_2990_ = v___x_2935_;
goto v_reusejp_2989_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v___y_2981_);
lean_ctor_set(v_reuseFailAlloc_3089_, 1, v___x_2988_);
v___x_2990_ = v_reuseFailAlloc_3089_;
goto v_reusejp_2989_;
}
v_reusejp_2989_:
{
lean_object* v___x_2991_; lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; lean_object* v___y_2999_; uint8_t v___y_3000_; 
v___x_2991_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2991_, 0, v___y_2974_);
lean_ctor_set(v___x_2991_, 1, v___x_2990_);
v___x_2992_ = l_Lean_Expr_const___override(v___x_2985_, v___x_2991_);
v___x_2993_ = lean_unsigned_to_nat(2u);
v___x_2994_ = lean_mk_empty_array_with_capacity(v___x_2993_);
lean_inc(v_fst_2943_);
v___x_2995_ = lean_array_push(v___x_2994_, v_fst_2943_);
lean_inc(v_fst_2932_);
v___x_2996_ = lean_array_push(v___x_2995_, v_fst_2932_);
v___x_2997_ = l_Lean_mkAppN(v___x_2992_, v___x_2996_);
lean_dec_ref(v___x_2996_);
v___x_2998_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_2997_, v___x_2998_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_2999_ = _res.v0;
v___y_3000_ = _res.v1;
}
if (v___y_3000_ == 0)
{
if (lean_obj_tag(v___y_2999_) == 1)
{
lean_object* v_a_3001_; lean_object* v___y_3002_; uint8_t v___y_3003_; 
v_a_3001_ = lean_ctor_get(v___y_2999_, 0);
lean_inc(v_a_3001_);
lean_dec_ref_known(v___y_2999_, 1);
lean_inc(v_snd_2944_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_snd_2944_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3002_ = _res.v0;
v___y_3003_ = _res.v1;
}
if (v___y_3003_ == 0)
{
lean_object* v___y_3004_; uint8_t v___y_3005_; 
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v___y_2924_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3004_ = _res.v0;
v___y_3005_ = _res.v1;
}
if (v___y_3005_ == 0)
{
lean_object* v___y_3006_; uint8_t v___y_3007_; 
lean_inc(v___y_2917_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v___y_2917_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3006_ = _res.v0;
v___y_3007_ = _res.v1;
}
if (v___y_3007_ == 0)
{
lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___x_3014_; lean_object* v___x_3015_; lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3008_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___closed__3));
v___x_3009_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3009_, 0, v___y_3006_);
lean_ctor_set(v___x_3009_, 1, v___x_2986_);
v___x_3010_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3010_, 0, v___y_3004_);
lean_ctor_set(v___x_3010_, 1, v___x_3009_);
v___x_3011_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3011_, 0, v___y_3002_);
lean_ctor_set(v___x_3011_, 1, v___x_3010_);
lean_inc_ref(v___x_3011_);
v___x_3012_ = l_Lean_mkConst(v___x_3008_, v___x_3011_);
v___x_3013_ = lean_unsigned_to_nat(5u);
v___x_3014_ = lean_mk_empty_array_with_capacity(v___x_3013_);
lean_inc(v_fst_2943_);
v___x_3015_ = lean_array_push(v___x_3014_, v_fst_2943_);
lean_inc(v_fst_2932_);
v___x_3016_ = lean_array_push(v___x_3015_, v_fst_2932_);
lean_inc(v_a_3001_);
v___x_3017_ = lean_array_push(v___x_3016_, v_a_3001_);
lean_inc(v_snd_2944_);
v___x_3018_ = lean_array_push(v___x_3017_, v_snd_2944_);
lean_inc_ref(v_e_2897_);
v___x_3019_ = lean_array_push(v___x_3018_, v_e_2897_);
v___x_3020_ = l_Lean_mkAppN(v___x_3012_, v___x_3019_);
lean_dec_ref(v___x_3019_);
lean_inc_ref(v___x_3020_);
v___x_3021_ = lean_infer_type(v___x_3020_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_3021_) == 0)
{
lean_object* v_a_3022_; lean_object* v___y_3023_; uint8_t v___y_3024_; 
v_a_3022_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_a_3022_);
lean_dec_ref_known(v___x_3021_, 1);
lean_inc(v___y_2917_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_2917_, v_a_3022_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3023_ = _res.v0;
v___y_3024_ = _res.v1;
}
if (v___y_3024_ == 0)
{
uint8_t v___x_3025_; 
v___x_3025_ = lean_unbox(v___y_3023_);
lean_dec(v___y_3023_);
if (v___x_3025_ == 0)
{
lean_object* v___y_3026_; uint8_t v___y_3027_; 
lean_dec_ref(v___x_3020_);
lean_del_object(v___x_2941_);
lean_inc(v_fst_2932_);
{
struct lean_results_1 _res = l_Lean_Meta_isMonad_x3f(v_fst_2932_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3026_ = _res.v0;
v___y_3027_ = _res.v1;
}
if (v___y_3027_ == 0)
{
if (lean_obj_tag(v___y_3026_) == 1)
{
lean_object* v_val_3028_; lean_object* v___x_3030_; uint8_t v_isShared_3031_; uint8_t v_isSharedCheck_3081_; 
v_val_3028_ = lean_ctor_get(v___y_3026_, 0);
v_isSharedCheck_3081_ = !lean_is_exclusive(v___y_3026_);
if (v_isSharedCheck_3081_ == 0)
{
v___x_3030_ = v___y_3026_;
v_isShared_3031_ = v_isSharedCheck_3081_;
goto v_resetjp_3029_;
}
else
{
lean_inc(v_val_3028_);
lean_dec(v___y_3026_);
v___x_3030_ = lean_box(0);
v_isShared_3031_ = v_isSharedCheck_3081_;
goto v_resetjp_3029_;
}
v_resetjp_3029_:
{
lean_object* v___y_3032_; uint8_t v___y_3033_; 
lean_inc(v_snd_2944_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_snd_2944_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3032_ = _res.v0;
v___y_3033_ = _res.v1;
}
if (v___y_3033_ == 0)
{
lean_object* v___y_3034_; uint8_t v___y_3035_; 
lean_inc(v_snd_2933_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_snd_2933_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3034_ = _res.v0;
v___y_3035_ = _res.v1;
}
if (v___y_3035_ == 0)
{
lean_object* v___x_3036_; uint8_t v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; lean_object* v___x_3048_; lean_object* v___x_3049_; lean_object* v___y_3050_; uint8_t v___y_3051_; 
v___x_3036_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___closed__5));
v___x_3037_ = 0;
v___x_3038_ = ((lean_object*)(l_Lean_Meta_coerceSimpleRecordingNames_x3f___closed__1));
v___x_3039_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___y_3034_);
lean_ctor_set(v___x_3039_, 1, v___x_2986_);
v___x_3040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3040_, 0, v___y_3032_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
v___x_3041_ = l_Lean_mkConst(v___x_3038_, v___x_3040_);
v___x_3042_ = lean_obj_once(&l_Lean_Meta_coerceMonadLift_x3f___closed__6, &l_Lean_Meta_coerceMonadLift_x3f___closed__6_once, _init_l_Lean_Meta_coerceMonadLift_x3f___closed__6);
v___x_3043_ = lean_unsigned_to_nat(3u);
v___x_3044_ = lean_mk_empty_array_with_capacity(v___x_3043_);
lean_inc_n(v_snd_2944_, 2);
v___x_3045_ = lean_array_push(v___x_3044_, v_snd_2944_);
v___x_3046_ = lean_array_push(v___x_3045_, v___x_3042_);
lean_inc(v_snd_2933_);
v___x_3047_ = lean_array_push(v___x_3046_, v_snd_2933_);
v___x_3048_ = l_Lean_mkAppN(v___x_3041_, v___x_3047_);
lean_dec_ref(v___x_3047_);
v___x_3049_ = l_Lean_mkForall(v___x_3036_, v___x_3037_, v_snd_2944_, v___x_3048_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_3049_, v___x_2998_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3050_ = _res.v0;
v___y_3051_ = _res.v1;
}
if (v___y_3051_ == 0)
{
if (lean_obj_tag(v___y_3050_) == 1)
{
lean_object* v_a_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___y_3066_; uint8_t v___y_3067_; 
v_a_3052_ = lean_ctor_get(v___y_3050_, 0);
lean_inc(v_a_3052_);
lean_dec_ref_known(v___y_3050_, 1);
v___x_3053_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___closed__9));
v___x_3054_ = l_Lean_mkConst(v___x_3053_, v___x_3011_);
v___x_3055_ = lean_unsigned_to_nat(8u);
v___x_3056_ = lean_mk_empty_array_with_capacity(v___x_3055_);
v___x_3057_ = lean_array_push(v___x_3056_, v_fst_2943_);
v___x_3058_ = lean_array_push(v___x_3057_, v_fst_2932_);
v___x_3059_ = lean_array_push(v___x_3058_, v_snd_2944_);
v___x_3060_ = lean_array_push(v___x_3059_, v_snd_2933_);
v___x_3061_ = lean_array_push(v___x_3060_, v_a_3001_);
v___x_3062_ = lean_array_push(v___x_3061_, v_a_3052_);
v___x_3063_ = lean_array_push(v___x_3062_, v_val_3028_);
v___x_3064_ = lean_array_push(v___x_3063_, v_e_2897_);
v___x_3065_ = l_Lean_mkAppN(v___x_3054_, v___x_3064_);
lean_dec_ref(v___x_3064_);
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v___x_3065_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3066_ = _res.v0;
v___y_3067_ = _res.v1;
}
if (v___y_3067_ == 0)
{
lean_object* v_fst_3068_; lean_object* v___x_3069_; 
v_fst_3068_ = lean_ctor_get(v___y_3066_, 0);
lean_inc_n(v_fst_3068_, 2);
lean_dec(v___y_3066_);
v___x_3069_ = lean_infer_type(v_fst_3068_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
if (lean_ptr_tag(v___x_3069_) == 0)
{
lean_object* v_a_3070_; lean_object* v___y_3071_; uint8_t v___y_3072_; 
v_a_3070_ = lean_ctor_get(v___x_3069_, 0);
lean_inc(v_a_3070_);
lean_dec_ref_known(v___x_3069_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_2917_, v_a_3070_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3071_ = _res.v0;
v___y_3072_ = _res.v1;
}
if (v___y_3072_ == 0)
{
uint8_t v___x_3073_; 
v___x_3073_ = lean_unbox(v___y_3071_);
lean_dec(v___y_3071_);
if (v___x_3073_ == 0)
{
uint8_t v_tag_3074_; 
lean_dec(v_fst_3068_);
lean_del_object(v___x_3030_);
v_tag_3074_ = 0;
struct lean_results_1 _res = {v___x_2998_, v_tag_3074_};
return _res;
}
else
{
lean_object* v___x_3076_; 
if (v_isShared_3031_ == 0)
{
lean_ctor_set(v___x_3030_, 0, v_fst_3068_);
v___x_3076_ = v___x_3030_;
goto v_reusejp_3075_;
}
else
{
lean_object* v_reuseFailAlloc_3078_; 
v_reuseFailAlloc_3078_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3078_, 0, v_fst_3068_);
v___x_3076_ = v_reuseFailAlloc_3078_;
goto v_reusejp_3075_;
}
v_reusejp_3075_:
{
uint8_t v_tag_3077_; 
v_tag_3077_ = 0;
struct lean_results_1 _res = {v___x_3076_, v_tag_3077_};
return _res;
}
}
}
else
{
lean_dec(v_fst_3068_);
lean_del_object(v___x_3030_);
v_a_2905_ = v___y_3071_;
goto v___jp_2904_;
}
}
else
{
lean_object* v_a_3079_; 
lean_dec(v_fst_3068_);
lean_del_object(v___x_3030_);
lean_dec(v___y_2917_);
v_a_3079_ = lean_ctor_get(v___x_3069_, 0);
lean_inc(v_a_3079_);
lean_dec_ref_known(v___x_3069_, 1);
v_a_2905_ = v_a_3079_;
goto v___jp_2904_;
}
}
else
{
lean_del_object(v___x_3030_);
lean_dec(v___y_2917_);
v_a_2905_ = v___y_3066_;
goto v___jp_2904_;
}
}
else
{
uint8_t v_tag_3080_; 
lean_dec(v___y_3050_);
lean_del_object(v___x_3030_);
lean_dec(v_val_3028_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3080_ = 0;
struct lean_results_1 _res = {v___x_2998_, v_tag_3080_};
return _res;
}
}
else
{
lean_del_object(v___x_3030_);
lean_dec(v_val_3028_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3050_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v___y_3032_);
lean_del_object(v___x_3030_);
lean_dec(v_val_3028_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3034_;
goto v___jp_2904_;
}
}
else
{
lean_del_object(v___x_3030_);
lean_dec(v_val_3028_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3032_;
goto v___jp_2904_;
}
}
}
else
{
uint8_t v_tag_3082_; 
lean_dec(v___y_3026_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3082_ = 0;
struct lean_results_1 _res = {v___x_2998_, v_tag_3082_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3026_;
goto v___jp_2904_;
}
}
else
{
lean_object* v___x_3084_; 
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 0, v___x_3020_);
v___x_3084_ = v___x_2941_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3086_; 
v_reuseFailAlloc_3086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3086_, 0, v___x_3020_);
v___x_3084_ = v_reuseFailAlloc_3086_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
uint8_t v_tag_3085_; 
v_tag_3085_ = 0;
struct lean_results_1 _res = {v___x_3084_, v_tag_3085_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_3020_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3023_;
goto v___jp_2904_;
}
}
else
{
lean_object* v_a_3087_; 
lean_dec_ref(v___x_3020_);
lean_dec_ref_known(v___x_3011_, 2);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3087_ = lean_ctor_get(v___x_3021_, 0);
lean_inc(v_a_3087_);
lean_dec_ref_known(v___x_3021_, 1);
v_a_2905_ = v_a_3087_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v___y_3004_);
lean_dec(v___y_3002_);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3006_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v___y_3002_);
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3004_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v_a_3001_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_3002_;
goto v___jp_2904_;
}
}
else
{
uint8_t v_tag_3088_; 
lean_dec(v___y_2999_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3088_ = 0;
struct lean_results_1 _res = {v___x_2998_, v_tag_3088_};
return _res;
}
}
else
{
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2999_;
goto v___jp_2904_;
}
}
}
}
else
{
lean_dec(v___y_2981_);
lean_dec(v___y_2974_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2983_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v___y_2974_);
lean_dec(v_u_2973_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2981_;
goto v___jp_2904_;
}
}
else
{
lean_object* v___x_3091_; uint8_t v_tag_3092_; 
lean_dec(v___y_2974_);
lean_dec(v_u_2973_);
lean_dec(v_u_2965_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v___x_3091_ = lean_box(0);
v_tag_3092_ = 0;
struct lean_results_1 _res = {v___x_3091_, v_tag_3092_};
return _res;
}
}
else
{
lean_dec(v___y_2974_);
lean_dec(v_u_2973_);
lean_dec(v_u_2965_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2978_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v___y_2974_);
lean_dec(v_u_2973_);
lean_dec(v_u_2965_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2976_;
goto v___jp_2904_;
}
}
else
{
lean_dec(v_u_2973_);
lean_dec(v_u_2972_);
lean_dec(v_u_2965_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_2905_ = v___y_2974_;
goto v___jp_2904_;
}
}
else
{
lean_object* v___x_3093_; 
lean_dec(v_u_2965_);
lean_dec(v_u_2964_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2969_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3093_, 0, _res.v0);
}
lean_dec_ref_known(v_a_2969_, 3);
v___y_2913_ = v___x_3093_;
goto v___jp_2912_;
}
}
else
{
lean_object* v___x_3094_; 
lean_dec(v_u_2965_);
lean_dec(v_u_2964_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2969_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3094_, 0, _res.v0);
}
lean_dec_ref_known(v_a_2969_, 3);
v___y_2913_ = v___x_3094_;
goto v___jp_2912_;
}
}
else
{
lean_object* v___x_3095_; 
lean_dec(v_u_2965_);
lean_dec(v_u_2964_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2969_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3095_, 0, _res.v0);
}
lean_dec(v_a_2969_);
v___y_2913_ = v___x_3095_;
goto v___jp_2912_;
}
}
else
{
lean_object* v_a_3096_; 
lean_dec(v_u_2965_);
lean_dec(v_u_2964_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3096_ = lean_ctor_get(v___x_2968_, 0);
lean_inc(v_a_3096_);
lean_dec_ref_known(v___x_2968_, 1);
v_a_2905_ = v_a_3096_;
goto v___jp_2904_;
}
}
else
{
lean_object* v_a_3097_; 
lean_dec(v_u_2965_);
lean_dec(v_u_2964_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3097_ = lean_ctor_get(v___x_2966_, 0);
lean_inc(v_a_3097_);
lean_dec_ref_known(v___x_2966_, 1);
v_a_2905_ = v_a_3097_;
goto v___jp_2904_;
}
}
else
{
lean_object* v___x_3098_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2961_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3098_, 0, _res.v0);
}
lean_dec_ref_known(v_a_2961_, 3);
v___y_2913_ = v___x_3098_;
goto v___jp_2912_;
}
}
else
{
lean_object* v___x_3099_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2961_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3099_, 0, _res.v0);
}
lean_dec_ref_known(v_a_2961_, 3);
v___y_2913_ = v___x_3099_;
goto v___jp_2912_;
}
}
else
{
lean_object* v___x_3100_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f___lam__0(v_a_2961_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___x_3100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3100_, 0, _res.v0);
}
lean_dec(v_a_2961_);
v___y_2913_ = v___x_3100_;
goto v___jp_2912_;
}
}
else
{
lean_object* v_a_3101_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3101_ = lean_ctor_get(v___x_2960_, 0);
lean_inc(v_a_3101_);
lean_dec_ref_known(v___x_2960_, 1);
v_a_2905_ = v_a_3101_;
goto v___jp_2904_;
}
}
else
{
lean_object* v_a_3102_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3102_ = lean_ctor_get(v___x_2958_, 0);
lean_inc(v_a_3102_);
lean_dec_ref_known(v___x_2958_, 1);
v_a_2905_ = v_a_3102_;
goto v___jp_2904_;
}
}
}
else
{
lean_object* v___y_3103_; uint8_t v___y_3104_; 
lean_del_object(v___x_2946_);
lean_del_object(v___x_2935_);
lean_dec(v___y_2924_);
lean_dec(v___y_2917_);
{
struct lean_results_1 _res = l_Lean_Meta_isMonad_x3f(v_fst_2932_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3103_ = _res.v0;
v___y_3104_ = _res.v1;
}
if (v___y_3104_ == 0)
{
if (lean_obj_tag(v___y_3103_) == 1)
{
lean_object* v___x_3105_; lean_object* v___x_3107_; 
v___x_3105_ = ((lean_object*)(l_Lean_Meta_coerceMonadLift_x3f___closed__11));
if (v_isShared_2942_ == 0)
{
lean_ctor_set(v___x_2941_, 0, v_fst_2943_);
v___x_3107_ = v___x_2941_;
goto v_reusejp_3106_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v_fst_2943_);
v___x_3107_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3106_;
}
v_reusejp_3106_:
{
lean_object* v___x_3109_; 
if (v_isShared_2931_ == 0)
{
lean_ctor_set(v___x_2930_, 0, v_snd_2944_);
v___x_3109_ = v___x_2930_;
goto v_reusejp_3108_;
}
else
{
lean_object* v_reuseFailAlloc_3140_; 
v_reuseFailAlloc_3140_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3140_, 0, v_snd_2944_);
v___x_3109_ = v_reuseFailAlloc_3140_;
goto v_reusejp_3108_;
}
v_reusejp_3108_:
{
lean_object* v___x_3111_; 
if (v_isShared_2923_ == 0)
{
lean_ctor_set_tag(v___x_2922_, 1);
lean_ctor_set(v___x_2922_, 0, v_snd_2933_);
v___x_3111_ = v___x_2922_;
goto v_reusejp_3110_;
}
else
{
lean_object* v_reuseFailAlloc_3139_; 
v_reuseFailAlloc_3139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3139_, 0, v_snd_2933_);
v___x_3111_ = v_reuseFailAlloc_3139_;
goto v_reusejp_3110_;
}
v_reusejp_3110_:
{
lean_object* v___x_3112_; lean_object* v_a_3114_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___y_3132_; uint8_t v___y_3133_; 
v___x_3112_ = lean_box(0);
v___x_3123_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3123_, 0, v_e_2897_);
v___x_3124_ = lean_unsigned_to_nat(6u);
v___x_3125_ = lean_mk_empty_array_with_capacity(v___x_3124_);
v___x_3126_ = lean_array_push(v___x_3125_, v___x_3107_);
v___x_3127_ = lean_array_push(v___x_3126_, v___x_3109_);
v___x_3128_ = lean_array_push(v___x_3127_, v___x_3111_);
v___x_3129_ = lean_array_push(v___x_3128_, v___x_3112_);
v___x_3130_ = lean_array_push(v___x_3129_, v___y_3103_);
v___x_3131_ = lean_array_push(v___x_3130_, v___x_3123_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppOptM(v___x_3105_, v___x_3131_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3132_ = _res.v0;
v___y_3133_ = _res.v1;
}
if (v___y_3133_ == 0)
{
lean_object* v___y_3134_; uint8_t v___y_3135_; 
{
struct lean_results_1 _res = l_Lean_Meta_expandCoe(v___y_3132_, v_a_2899_, v_a_2900_, v_a_2901_, v_a_2902_);
v___y_3134_ = _res.v0;
v___y_3135_ = _res.v1;
}
if (v___y_3135_ == 0)
{
lean_object* v_fst_3136_; lean_object* v___x_3137_; uint8_t v_tag_3138_; 
lean_dec(v___y_2948_);
v_fst_3136_ = lean_ctor_get(v___y_3134_, 0);
lean_inc(v_fst_3136_);
lean_dec(v___y_3134_);
v___x_3137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3137_, 0, v_fst_3136_);
v_tag_3138_ = 0;
struct lean_results_1 _res = {v___x_3137_, v_tag_3138_};
return _res;
}
else
{
v_a_3114_ = v___y_3134_;
goto v___jp_3113_;
}
}
else
{
v_a_3114_ = v___y_3132_;
goto v___jp_3113_;
}
v___jp_3113_:
{
uint8_t v___x_3115_; 
v___x_3115_ = l_Lean_Exception_isInterrupt(v_a_3114_);
if (v___x_3115_ == 0)
{
uint8_t v___x_3116_; 
lean_inc_ref(v_a_3114_);
v___x_3116_ = l_Lean_Exception_isRuntime(v_a_3114_);
if (v___x_3116_ == 0)
{
lean_object* v___y_3117_; uint8_t v___y_3118_; 
lean_dec_ref(v_a_3114_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2948_, v_a_2900_, v_a_2902_);
v___y_3117_ = _res.v0;
v___y_3118_ = _res.v1;
}
if (v___y_3118_ == 0)
{
uint8_t v_tag_3119_; 
lean_dec(v___y_3117_);
v_tag_3119_ = 0;
struct lean_results_1 _res = {v___x_3112_, v_tag_3119_};
return _res;
}
else
{
uint8_t v_tag_3120_; 
v_tag_3120_ = 1;
struct lean_results_1 _res = {v___y_3117_, v_tag_3120_};
return _res;
}
}
else
{
uint8_t v_tag_3121_; 
lean_dec(v___y_2948_);
v_tag_3121_ = 1;
struct lean_results_1 _res = {v_a_3114_, v_tag_3121_};
return _res;
}
}
else
{
uint8_t v_tag_3122_; 
lean_dec(v___y_2948_);
v_tag_3122_ = 1;
struct lean_results_1 _res = {v_a_3114_, v_tag_3122_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___y_3142_; uint8_t v___y_3143_; 
lean_dec(v___y_3103_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2922_);
lean_dec_ref(v_e_2897_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_2948_, v_a_2900_, v_a_2902_);
v___y_3142_ = _res.v0;
v___y_3143_ = _res.v1;
}
if (v___y_3143_ == 0)
{
lean_object* v___x_3144_; uint8_t v_tag_3145_; 
lean_dec(v___y_3142_);
v___x_3144_ = lean_box(0);
v_tag_3145_ = 0;
struct lean_results_1 _res = {v___x_3144_, v_tag_3145_};
return _res;
}
else
{
uint8_t v_tag_3146_; 
v_tag_3146_ = 1;
struct lean_results_1 _res = {v___y_3142_, v_tag_3146_};
return _res;
}
}
}
else
{
lean_dec(v___y_2948_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_dec(v_snd_2933_);
lean_del_object(v___x_2930_);
lean_del_object(v___x_2922_);
lean_dec_ref(v_e_2897_);
struct lean_results_1 _res = {v___y_3103_, v___y_3104_};
return _res;
}
}
}
else
{
uint8_t v_tag_3147_; 
lean_dec(v___y_2948_);
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_del_object(v___x_2930_);
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3147_ = 1;
struct lean_results_1 _res = {v___y_2950_, v_tag_3147_};
return _res;
}
}
else
{
uint8_t v_tag_3148_; 
lean_del_object(v___x_2946_);
lean_dec(v_snd_2944_);
lean_dec(v_fst_2943_);
lean_del_object(v___x_2941_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_del_object(v___x_2930_);
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3148_ = 1;
struct lean_results_1 _res = {v___y_2948_, v_tag_3148_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3151_; uint8_t v_tag_3152_; 
lean_dec(v___y_2937_);
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_del_object(v___x_2930_);
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v___x_3151_ = lean_box(0);
v_tag_3152_ = 0;
struct lean_results_1 _res = {v___x_3151_, v_tag_3152_};
return _res;
}
}
else
{
uint8_t v_tag_3153_; 
lean_del_object(v___x_2935_);
lean_dec(v_snd_2933_);
lean_dec(v_fst_2932_);
lean_del_object(v___x_2930_);
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3153_ = 1;
struct lean_results_1 _res = {v___y_2937_, v_tag_3153_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3156_; uint8_t v_tag_3157_; 
lean_dec(v___y_2926_);
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v___x_3156_ = lean_box(0);
v_tag_3157_ = 0;
struct lean_results_1 _res = {v___x_3156_, v_tag_3157_};
return _res;
}
}
else
{
uint8_t v_tag_3158_; 
lean_dec(v___y_2924_);
lean_del_object(v___x_2922_);
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_tag_3158_ = 1;
struct lean_results_1 _res = {v___y_2926_, v_tag_3158_};
return _res;
}
}
}
else
{
lean_object* v_a_3160_; uint8_t v_tag_3161_; 
lean_dec(v___y_2917_);
lean_dec_ref(v_e_2897_);
v_a_3160_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_3160_);
lean_dec_ref_known(v___x_2919_, 1);
v_tag_3161_ = 1;
struct lean_results_1 _res = {v_a_3160_, v_tag_3161_};
return _res;
}
v___jp_2904_:
{
uint8_t v___x_2906_; 
v___x_2906_ = l_Lean_Exception_isInterrupt(v_a_2905_);
if (v___x_2906_ == 0)
{
uint8_t v___x_2907_; 
lean_inc_ref(v_a_2905_);
v___x_2907_ = l_Lean_Exception_isRuntime(v_a_2905_);
if (v___x_2907_ == 0)
{
lean_object* v___x_2908_; uint8_t v_tag_2909_; 
lean_dec_ref(v_a_2905_);
v___x_2908_ = lean_box(0);
v_tag_2909_ = 0;
struct lean_results_1 _res = {v___x_2908_, v_tag_2909_};
return _res;
}
else
{
uint8_t v_tag_2910_; 
v_tag_2910_ = 1;
struct lean_results_1 _res = {v_a_2905_, v_tag_2910_};
return _res;
}
}
else
{
uint8_t v_tag_2911_; 
v_tag_2911_ = 1;
struct lean_results_1 _res = {v_a_2905_, v_tag_2911_};
return _res;
}
}
v___jp_2912_:
{
lean_object* v_a_2914_; lean_object* v_a_2915_; uint8_t v_tag_2916_; 
v_a_2914_ = lean_ctor_get(v___y_2913_, 0);
lean_inc(v_a_2914_);
lean_dec_ref(v___y_2913_);
v_a_2915_ = lean_ctor_get(v_a_2914_, 0);
lean_inc(v_a_2915_);
lean_dec(v_a_2914_);
v_tag_2916_ = 0;
struct lean_results_1 _res = {v_a_2915_, v_tag_2916_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceMonadLift_x3f___boxed(lean_object* v_e_3162_, lean_object* v_expectedType_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_){
_start:
{
lean_object* v_res_3169_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f(v_e_3162_, v_expectedType_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_);
v_res_3169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3169_, 0, _res.v0);
}
lean_dec(v_a_3167_);
lean_dec_ref(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec_ref(v_a_3164_);
return v_res_3169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerceCollectingNames_x3f(lean_object* v_expr_3170_, lean_object* v_expectedType_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_){
_start:
{
lean_object* v___y_3177_; uint8_t v___y_3178_; 
lean_inc_ref(v_expectedType_3171_);
lean_inc_ref(v_expr_3170_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceMonadLift_x3f(v_expr_3170_, v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3177_ = _res.v0;
v___y_3178_ = _res.v1;
}
if (v___y_3178_ == 0)
{
if (lean_obj_tag(v___y_3177_) == 1)
{
lean_object* v_val_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3189_; 
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_val_3179_ = lean_ctor_get(v___y_3177_, 0);
v_isSharedCheck_3189_ = !lean_is_exclusive(v___y_3177_);
if (v_isSharedCheck_3189_ == 0)
{
v___x_3181_ = v___y_3177_;
v_isShared_3182_ = v_isSharedCheck_3189_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_val_3179_);
lean_dec(v___y_3177_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3189_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3186_; 
v___x_3183_ = lean_box(0);
v___x_3184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3184_, 0, v_val_3179_);
lean_ctor_set(v___x_3184_, 1, v___x_3183_);
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 0, v___x_3184_);
v___x_3186_ = v___x_3181_;
goto v_reusejp_3185_;
}
else
{
lean_object* v_reuseFailAlloc_3188_; 
v_reuseFailAlloc_3188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3188_, 0, v___x_3184_);
v___x_3186_ = v_reuseFailAlloc_3188_;
goto v_reusejp_3185_;
}
v_reusejp_3185_:
{
uint8_t v_tag_3187_; 
v_tag_3187_ = 0;
struct lean_results_1 _res = {v___x_3186_, v_tag_3187_};
return _res;
}
}
}
else
{
lean_object* v___y_3190_; uint8_t v___y_3191_; 
lean_dec(v___y_3177_);
lean_inc_ref(v_expectedType_3171_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3190_ = _res.v0;
v___y_3191_ = _res.v1;
}
if (v___y_3191_ == 0)
{
uint8_t v___x_3192_; 
v___x_3192_ = l_Lean_Expr_isForall(v___y_3190_);
lean_dec(v___y_3190_);
if (v___x_3192_ == 0)
{
return l_Lean_Meta_coerceSimpleRecordingNames_x3f(v_expr_3170_, v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
}
else
{
lean_object* v___y_3195_; uint8_t v___y_3196_; 
lean_inc_ref(v_expr_3170_);
{
struct lean_results_1 _res = l_Lean_Meta_coerceToFunction_x3f(v_expr_3170_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
if (v___y_3196_ == 0)
{
if (lean_obj_tag(v___y_3195_) == 1)
{
lean_object* v_val_3197_; lean_object* v___x_3198_; 
v_val_3197_ = lean_ctor_get(v___y_3195_, 0);
lean_inc_n(v_val_3197_, 2);
lean_dec_ref_known(v___y_3195_, 1);
v___x_3198_ = lean_infer_type(v_val_3197_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
if (lean_ptr_tag(v___x_3198_) == 0)
{
lean_object* v_a_3199_; lean_object* v___x_3201_; uint8_t v_isShared_3202_; uint8_t v_isSharedCheck_3215_; 
v_a_3199_ = lean_ctor_get(v___x_3198_, 0);
v_isSharedCheck_3215_ = !lean_is_exclusive(v___x_3198_);
if (v_isSharedCheck_3215_ == 0)
{
v___x_3201_ = v___x_3198_;
v_isShared_3202_ = v_isSharedCheck_3215_;
goto v_resetjp_3200_;
}
else
{
lean_inc(v_a_3199_);
lean_dec(v___x_3198_);
v___x_3201_ = lean_box(0);
v_isShared_3202_ = v_isSharedCheck_3215_;
goto v_resetjp_3200_;
}
v_resetjp_3200_:
{
lean_object* v___y_3203_; uint8_t v___y_3204_; 
lean_inc_ref(v_expectedType_3171_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_3199_, v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3203_ = _res.v0;
v___y_3204_ = _res.v1;
}
if (v___y_3204_ == 0)
{
uint8_t v___x_3205_; 
v___x_3205_ = lean_unbox(v___y_3203_);
lean_dec(v___y_3203_);
if (v___x_3205_ == 0)
{
lean_del_object(v___x_3201_);
lean_dec(v_val_3197_);
return l_Lean_Meta_coerceSimpleRecordingNames_x3f(v_expr_3170_, v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
}
else
{
lean_object* v___x_3208_; lean_object* v___x_3209_; lean_object* v___x_3211_; 
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v___x_3208_ = lean_box(0);
v___x_3209_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3209_, 0, v_val_3197_);
lean_ctor_set(v___x_3209_, 1, v___x_3208_);
if (v_isShared_3202_ == 0)
{
lean_ctor_set_tag(v___x_3201_, 1);
lean_ctor_set(v___x_3201_, 0, v___x_3209_);
v___x_3211_ = v___x_3201_;
goto v_reusejp_3210_;
}
else
{
lean_object* v_reuseFailAlloc_3213_; 
v_reuseFailAlloc_3213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3213_, 0, v___x_3209_);
v___x_3211_ = v_reuseFailAlloc_3213_;
goto v_reusejp_3210_;
}
v_reusejp_3210_:
{
uint8_t v_tag_3212_; 
v_tag_3212_ = 0;
struct lean_results_1 _res = {v___x_3211_, v_tag_3212_};
return _res;
}
}
}
else
{
uint8_t v_tag_3214_; 
lean_del_object(v___x_3201_);
lean_dec(v_val_3197_);
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_tag_3214_ = 1;
struct lean_results_1 _res = {v___y_3203_, v_tag_3214_};
return _res;
}
}
}
else
{
lean_object* v_a_3216_; uint8_t v_tag_3217_; 
lean_dec(v_val_3197_);
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_a_3216_ = lean_ctor_get(v___x_3198_, 0);
lean_inc(v_a_3216_);
lean_dec_ref_known(v___x_3198_, 1);
v_tag_3217_ = 1;
struct lean_results_1 _res = {v_a_3216_, v_tag_3217_};
return _res;
}
}
else
{
lean_dec(v___y_3195_);
return l_Lean_Meta_coerceSimpleRecordingNames_x3f(v_expr_3170_, v_expectedType_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
}
}
else
{
uint8_t v_tag_3220_; 
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_tag_3220_ = 1;
struct lean_results_1 _res = {v___y_3195_, v_tag_3220_};
return _res;
}
}
}
else
{
uint8_t v_tag_3221_; 
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_tag_3221_ = 1;
struct lean_results_1 _res = {v___y_3190_, v_tag_3221_};
return _res;
}
}
}
else
{
uint8_t v_tag_3222_; 
lean_dec_ref(v_expectedType_3171_);
lean_dec_ref(v_expr_3170_);
v_tag_3222_ = 1;
struct lean_results_1 _res = {v___y_3177_, v_tag_3222_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerceCollectingNames_x3f___boxed(lean_object* v_expr_3223_, lean_object* v_expectedType_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_){
_start:
{
lean_object* v_res_3230_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceCollectingNames_x3f(v_expr_3223_, v_expectedType_3224_, v_a_3225_, v_a_3226_, v_a_3227_, v_a_3228_);
v_res_3230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3230_, 0, _res.v0);
}
lean_dec(v_a_3228_);
lean_dec_ref(v_a_3227_);
lean_dec(v_a_3226_);
lean_dec_ref(v_a_3225_);
return v_res_3230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_coerce_x3f(lean_object* v_expr_3231_, lean_object* v_expectedType_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_){
_start:
{
lean_object* v___y_3238_; uint8_t v___y_3239_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerceCollectingNames_x3f(v_expr_3231_, v_expectedType_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_);
v___y_3238_ = _res.v0;
v___y_3239_ = _res.v1;
}
if (v___y_3239_ == 0)
{
if (!lean_is_scalar(v___y_3238_))
{
lean_object* v_a_3242_; lean_object* v___x_3244_; uint8_t v_isShared_3245_; uint8_t v_isSharedCheck_3251_; 
v_a_3242_ = lean_ctor_get(v___y_3238_, 0);
v_isSharedCheck_3251_ = !lean_is_exclusive(v___y_3238_);
if (v_isSharedCheck_3251_ == 0)
{
v___x_3244_ = v___y_3238_;
v_isShared_3245_ = v_isSharedCheck_3251_;
goto v_resetjp_3243_;
}
else
{
lean_inc(v_a_3242_);
lean_dec(v___y_3238_);
v___x_3244_ = lean_box(0);
v_isShared_3245_ = v_isSharedCheck_3251_;
goto v_resetjp_3243_;
}
v_resetjp_3243_:
{
lean_object* v_fst_3246_; lean_object* v___x_3248_; 
v_fst_3246_ = lean_ctor_get(v_a_3242_, 0);
lean_inc(v_fst_3246_);
lean_dec(v_a_3242_);
if (v_isShared_3245_ == 0)
{
lean_ctor_set(v___x_3244_, 0, v_fst_3246_);
v___x_3248_ = v___x_3244_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3250_; 
v_reuseFailAlloc_3250_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3250_, 0, v_fst_3246_);
v___x_3248_ = v_reuseFailAlloc_3250_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
uint8_t v_tag_3249_; 
v_tag_3249_ = 0;
struct lean_results_1 _res = {v___x_3248_, v_tag_3249_};
return _res;
}
}
}
else
switch(lean_unbox(v___y_3238_))
{
case 0:
{
lean_object* v___x_3240_; uint8_t v_tag_3241_; 
v___x_3240_ = lean_box(0);
v_tag_3241_ = 0;
struct lean_results_1 _res = {v___x_3240_, v_tag_3241_};
return _res;
}
case 2:
{
lean_object* v___x_3252_; uint8_t v_tag_3253_; 
v___x_3252_ = lean_box(2);
v_tag_3253_ = 0;
struct lean_results_1 _res = {v___x_3252_, v_tag_3253_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_3254_; 
v_tag_3254_ = 1;
struct lean_results_1 _res = {v___y_3238_, v_tag_3254_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_coerce_x3f___boxed(lean_object* v_expr_3255_, lean_object* v_expectedType_3256_, lean_object* v_a_3257_, lean_object* v_a_3258_, lean_object* v_a_3259_, lean_object* v_a_3260_, lean_object* v_a_3261_){
_start:
{
lean_object* v_res_3262_; 
{
struct lean_results_1 _res = l_Lean_Meta_coerce_x3f(v_expr_3255_, v_expectedType_3256_, v_a_3257_, v_a_3258_, v_a_3259_, v_a_3260_);
v_res_3262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3262_, 0, _res.v0);
}
lean_dec(v_a_3260_);
lean_dec_ref(v_a_3259_);
lean_dec(v_a_3258_);
lean_dec_ref(v_a_3257_);
return v_res_3262_;
}
}
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Coe(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1863807188____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_coeDeclAttr = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_coeDeclAttr);
lean_dec_ref(res);
res = l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Coe_0__Lean_Meta_coeDeclAttr___regBuiltin_Lean_Meta_coeDeclAttr_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Coe_0__Lean_Meta_initFn_00___x40_Lean_Meta_Coe_1330821246____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_autoLift = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_autoLift);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Coe(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_ExtraModUses(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Coe(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Coe(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Coe(builtin);
}
#ifdef __cplusplus
}
#endif
